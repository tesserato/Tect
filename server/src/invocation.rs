//! Lazy planning of logical component applications during architectural analysis.
//!
//! The planner works only with abstract artifact-occurrence identities. It
//! does not hold artifact values, invoke components, or manage execution state.

use crate::combine::{CombinationError, ExpansionExpr};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashSet};

/// Identity of one abstract artifact occurrence.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct ArtifactOccurrenceId(pub u64);

/// Identity of one logical application of a component contract.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct LogicalInvocationId(pub u64);

/// Identity of one collection occurrence in an analysis path.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct CollectionInstanceId(pub u64);

/// Identity shared by the logical applications derived from one expansion.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct ExpansionGroupId(pub u64);

/// The abstract source of one collection occurrence.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CollectionProducer {
    /// A collection supplied as an external input to the root architecture.
    ExternalInput,
    /// A collection-valued output of one ordinary logical application.
    LogicalInvocation(LogicalInvocationId),
    /// Unit output occurrences grouped by one expanded application.
    ExpansionGroup(ExpansionGroupId),
}

/// One abstract collection occurrence produced by a logical application or expansion group.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CollectionInstance {
    pub id: CollectionInstanceId,
    pub producer: CollectionProducer,
    pub producer_function_uid: u32,
    pub branch_index: usize,
    pub artifact_uid: u32,
    /// Abstract member occurrences. These identities do not refer to values.
    pub members: Vec<ArtifactOccurrenceId>,
}

/// How completely an expansion group could be enumerated during analysis.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ExpansionPlanningStatus {
    /// Every required collection size was known and all bindings were derived.
    Exact,
    /// At least one required collection size was not supplied.
    UnknownCardinality,
    /// A product or member identity exceeded the representable range.
    Overflow,
    /// The exact product exceeded the configured logical-invocation budget.
    BudgetExceeded,
    /// The matched inputs violated planner invariants.
    InvalidBindings,
    /// A `zip` function was given collections of different sizes.
    SizeMismatch,
}

/// One analysis-path group of logical applications expanded over collection inputs.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ExpansionGroup {
    pub id: ExpansionGroupId,
    pub function_uid: u32,
    /// Abstract collection occurrences that triggered this expansion.
    pub input_collections: Vec<CollectionInstanceId>,
    /// Exact count when all dimensions were known and representable.
    pub planned_invocations: Option<usize>,
    pub status: ExpansionPlanningStatus,
}

/// How one function-contract input is bound for a logical application.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum InputBinding {
    /// A unitary artifact occurrence supplied independently of expansion.
    Occurrence {
        input_index: usize,
        occurrence: ArtifactOccurrenceId,
    },
    /// A collection supplied as a whole to a collection-valued input.
    Collection {
        input_index: usize,
        collection: CollectionInstanceId,
    },
    /// One member selected from a collection for a unitary input.
    CollectionMember {
        input_index: usize,
        collection: CollectionInstanceId,
        occurrence: ArtifactOccurrenceId,
    },
}

impl InputBinding {
    pub fn input_index(self) -> usize {
        match self {
            Self::Occurrence { input_index, .. }
            | Self::Collection { input_index, .. }
            | Self::CollectionMember { input_index, .. } => input_index,
        }
    }
}

/// A collection instance assigned to one unitary function input.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CollectionInput {
    pub input_index: usize,
    pub collection: CollectionInstance,
}

/// One abstract application of a function contract to selected input bindings.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct LogicalInvocation {
    pub id: LogicalInvocationId,
    pub function_uid: u32,
    /// Sorted by the input position in the function contract.
    pub inputs: Vec<InputBinding>,
    pub expansion_group: Option<ExpansionGroupId>,
    /// Collection instances whose members define this expansion.
    pub collection_context: Vec<CollectionInstanceId>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvocationPlanError {
    DuplicateInputIndex(usize),
    DuplicateOrdinaryOccurrence(ArtifactOccurrenceId),
    DuplicateOrdinaryCollection(CollectionInstanceId),
    DuplicateCollectionId(CollectionInstanceId),
    CollectionReusedAcrossInputs(CollectionInstanceId),
    DuplicateMemberOccurrenceAcrossInputs(ArtifactOccurrenceId),
    DuplicateMemberWithinCollection {
        collection_id: CollectionInstanceId,
        occurrence_id: ArtifactOccurrenceId,
    },
    MemberBindingCannotBeOrdinaryInput(usize),
    ExpansionGroupRequired,
    UnexpectedExpansionGroup,
    CombinationCountOverflow,
    InvocationIdRangeOverflow,
    /// A `zip` function was given collections of different sizes.
    ZipSizeMismatch,
}

/// With no written expression, one collection expands on its own and several
/// combine as a product.
fn default_shape(collection_inputs: &[CollectionInput]) -> Option<ExpansionExpr> {
    let mut leaves: Vec<ExpansionExpr> = collection_inputs.iter()
        .map(|input| ExpansionExpr::Input(input.input_index))
        .collect();
    match leaves.len() {
        0 => None,
        1 => leaves.pop(),
        _ => Some(ExpansionExpr::Product(leaves)),
    }
}

/// Lazily derives logical applications for a set of already-resolved inputs.
///
/// Each collection instance can supply only one contract input. This preserves
/// Tect's distinct-occurrence rule: a collection occurrence cannot be reused
/// to satisfy two input slots. Separate collection instances remain separate
/// dimensions and form a Cartesian product.
#[derive(Debug)]
pub struct InvocationPlanner {
    function_uid: u32,
    ordinary_inputs: Vec<InputBinding>,
    collection_inputs: Vec<CollectionInput>,
    collection_context: Vec<CollectionInstanceId>,
    expansion_group: Option<ExpansionGroupId>,
    /// How the collection inputs combine; `None` when nothing expands.
    shape: Option<ExpansionExpr>,
    /// Member counts by input position.
    sizes: BTreeMap<usize, usize>,
    /// Applications derived so far, which is the next combination to take.
    cursor: usize,
    next_id: Option<LogicalInvocationId>,
    remaining: usize,
}

impl InvocationPlanner {
    pub fn new(
        start_id: LogicalInvocationId,
        function_uid: u32,
        shape: Option<ExpansionExpr>,
        expansion_group: Option<ExpansionGroupId>,
        mut ordinary_inputs: Vec<InputBinding>,
        mut collection_inputs: Vec<CollectionInput>,
    ) -> Result<Self, InvocationPlanError> {
        if collection_inputs.is_empty() && expansion_group.is_some() {
            return Err(InvocationPlanError::UnexpectedExpansionGroup);
        }
        if !collection_inputs.is_empty() && expansion_group.is_none() {
            return Err(InvocationPlanError::ExpansionGroupRequired);
        }

        ordinary_inputs.sort_by_key(|input| input.input_index());
        collection_inputs.sort_by_key(|input| input.input_index);

        let mut input_indices = HashSet::new();
        let mut ordinary_occurrences = HashSet::new();
        let mut ordinary_collections = HashSet::new();

        for input in &ordinary_inputs {
            if !input_indices.insert(input.input_index()) {
                return Err(InvocationPlanError::DuplicateInputIndex(input.input_index()));
            }
            match input {
                InputBinding::Occurrence { occurrence, .. } => {
                    if !ordinary_occurrences.insert(*occurrence) {
                        return Err(InvocationPlanError::DuplicateOrdinaryOccurrence(*occurrence));
                    }
                }
                InputBinding::Collection { collection, .. } => {
                    if !ordinary_collections.insert(*collection) {
                        return Err(InvocationPlanError::DuplicateOrdinaryCollection(*collection));
                    }
                }
                InputBinding::CollectionMember { input_index, .. } => {
                    return Err(InvocationPlanError::MemberBindingCannotBeOrdinaryInput(
                        *input_index,
                    ));
                }
            }
        }

        let mut collection_ids = HashSet::new();
        let mut all_occurrences = ordinary_occurrences;
        for input in &collection_inputs {
            if !input_indices.insert(input.input_index) {
                return Err(InvocationPlanError::DuplicateInputIndex(input.input_index));
            }
            if ordinary_collections.contains(&input.collection.id) {
                return Err(InvocationPlanError::CollectionReusedAcrossInputs(input.collection.id));
            }
            if !collection_ids.insert(input.collection.id) {
                return Err(InvocationPlanError::DuplicateCollectionId(input.collection.id));
            }

            let mut members = HashSet::new();
            for occurrence in &input.collection.members {
                if !members.insert(*occurrence) {
                    return Err(InvocationPlanError::DuplicateMemberWithinCollection {
                        collection_id: input.collection.id,
                        occurrence_id: *occurrence,
                    });
                }
                if !all_occurrences.insert(*occurrence) {
                    return Err(InvocationPlanError::DuplicateMemberOccurrenceAcrossInputs(
                        *occurrence,
                    ));
                }
            }
        }

        let sizes: BTreeMap<usize, usize> = collection_inputs
            .iter()
            .map(|input| (input.input_index, input.collection.members.len()))
            .collect();
        let shape = shape.or_else(|| default_shape(&collection_inputs));
        let remaining = match &shape {
            Some(shape) => shape.count(&|index| sizes[&index]).map_err(|error| match error {
                CombinationError::Overflow => InvocationPlanError::CombinationCountOverflow,
                CombinationError::SizeMismatch => InvocationPlanError::ZipSizeMismatch,
            })?,
            None => 1,
        };

        if remaining > 0 {
            let last_offset = u64::try_from(remaining - 1)
                .map_err(|_| InvocationPlanError::InvocationIdRangeOverflow)?;
            start_id
                .0
                .checked_add(last_offset)
                .ok_or(InvocationPlanError::InvocationIdRangeOverflow)?;
        }

        let collection_context = collection_inputs
            .iter()
            .map(|input| input.collection.id)
            .collect();

        Ok(Self {
            function_uid,
            ordinary_inputs,
            collection_inputs,
            collection_context,
            expansion_group,
            shape,
            sizes,
            cursor: 0,
            next_id: (remaining > 0).then_some(start_id),
            remaining,
        })
    }

    #[cfg(test)]
    pub fn planned_count(&self) -> usize {
        self.remaining
    }

}

impl Iterator for InvocationPlanner {
    type Item = LogicalInvocation;

    fn next(&mut self) -> Option<Self::Item> {
        let id = self.next_id?;

        let mut positions = Vec::new();
        if let Some(shape) = &self.shape {
            shape.at(self.cursor, &|index| self.sizes[&index], &mut positions);
        }
        self.cursor += 1;

        let mut inputs = self.ordinary_inputs.clone();
        inputs.extend(positions.into_iter().filter_map(|(input_index, member)| {
            let collection_input = self.collection_inputs.iter()
                .find(|input| input.input_index == input_index)?;
            Some(InputBinding::CollectionMember {
                input_index,
                collection: collection_input.collection.id,
                occurrence: *collection_input.collection.members.get(member)?,
            })
        }));
        inputs.sort_by_key(|input| input.input_index());

        self.remaining -= 1;
        self.next_id = if self.remaining == 0 {
            None
        } else {
            Some(LogicalInvocationId(id.0 + 1))
        };

        Some(LogicalInvocation {
            id,
            function_uid: self.function_uid,
            inputs,
            expansion_group: self.expansion_group,
            collection_context: self.collection_context.clone(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn occurrence(id: u64) -> ArtifactOccurrenceId {
        ArtifactOccurrenceId(id)
    }

    fn collection(id: u64, artifact_uid: u32, members: &[u64]) -> CollectionInstance {
        CollectionInstance {
            id: CollectionInstanceId(id),
            producer: CollectionProducer::LogicalInvocation(LogicalInvocationId(id + 100)),
            producer_function_uid: artifact_uid + 1000,
            branch_index: 0,
            artifact_uid,
            members: members.iter().copied().map(occurrence).collect(),
        }
    }

    fn planner(collections: Vec<CollectionInput>) -> InvocationPlanner {
        InvocationPlanner::new(
            LogicalInvocationId(10),
            77,
            None,
            (!collections.is_empty()).then_some(ExpansionGroupId(5)),
            vec![],
            collections,
        ).unwrap()
    }

    #[test]
    fn plans_cartesian_product_for_two_collection_inputs() {
        let plan = planner(vec![
            CollectionInput { input_index: 0, collection: collection(1, 11, &[1, 2, 3]) },
            CollectionInput { input_index: 1, collection: collection(2, 12, &[4, 5, 6, 7]) },
        ]);
        assert_eq!(plan.planned_count(), 12);
        let invocations: Vec<_> = plan.collect();

        assert_eq!(invocations.len(), 12);
        assert_eq!(invocations[0].inputs, vec![
            InputBinding::CollectionMember {
                input_index: 0,
                collection: CollectionInstanceId(1),
                occurrence: occurrence(1),
            },
            InputBinding::CollectionMember {
                input_index: 1,
                collection: CollectionInstanceId(2),
                occurrence: occurrence(4),
            },
        ]);
        assert_eq!(invocations[11].inputs, vec![
            InputBinding::CollectionMember {
                input_index: 0,
                collection: CollectionInstanceId(1),
                occurrence: occurrence(3),
            },
            InputBinding::CollectionMember {
                input_index: 1,
                collection: CollectionInstanceId(2),
                occurrence: occurrence(7),
            },
        ]);
        assert_eq!(invocations.first().unwrap().id, LogicalInvocationId(10));
        assert_eq!(invocations.last().unwrap().id, LogicalInvocationId(21));
        assert!(invocations.iter().all(|invocation|
            invocation.expansion_group == Some(ExpansionGroupId(5))
        ));
    }

    #[test]
    fn empty_collection_produces_no_logical_invocations() {
        let plan = planner(vec![CollectionInput {
            input_index: 0,
            collection: collection(1, 11, &[]),
        }]);
        assert_eq!(plan.planned_count(), 0);
        assert_eq!(plan.count(), 0);
    }

    #[test]
    fn ordinary_inputs_are_shared_by_reference_across_expansion_siblings() {
        let shared_collection = collection(9, 90, &[90, 91]);
        let ordinary = vec![
            InputBinding::Occurrence { input_index: 2, occurrence: occurrence(80) },
            InputBinding::Collection {
                input_index: 3,
                collection: shared_collection.id,
            },
        ];
        let plan = InvocationPlanner::new(
            LogicalInvocationId(0),
            77,
            None,
            Some(ExpansionGroupId(1)),
            ordinary.clone(),
            vec![CollectionInput {
                input_index: 0,
                collection: collection(1, 11, &[1, 2]),
            }],
        ).unwrap();
        let invocations: Vec<_> = plan.collect();

        assert_eq!(invocations.len(), 2);
        for invocation in invocations {
            assert!(invocation.inputs.contains(&ordinary[0]));
            assert!(invocation.inputs.contains(&ordinary[1]));
        }
    }

    #[test]
    fn one_collection_instance_cannot_fill_two_input_slots() {
        let shared = collection(1, 11, &[1, 2, 3]);
        let result = InvocationPlanner::new(
            LogicalInvocationId(0),
            77,
            None,
            Some(ExpansionGroupId(1)),
            vec![],
            vec![
                CollectionInput { input_index: 0, collection: shared.clone() },
                CollectionInput { input_index: 1, collection: shared },
            ],
        );
        assert_eq!(
            result.unwrap_err(),
            InvocationPlanError::DuplicateCollectionId(CollectionInstanceId(1))
        );
    }

    #[test]
    fn whole_collection_and_member_binding_cannot_reuse_one_collection() {
        let shared = collection(1, 11, &[1, 2]);
        let result = InvocationPlanner::new(
            LogicalInvocationId(0),
            77,
            None,
            Some(ExpansionGroupId(1)),
            vec![InputBinding::Collection {
                input_index: 0,
                collection: shared.id,
            }],
            vec![CollectionInput { input_index: 1, collection: shared }],
        );
        assert_eq!(
            result.unwrap_err(),
            InvocationPlanError::CollectionReusedAcrossInputs(CollectionInstanceId(1))
        );
    }

    #[test]
    fn distinct_collection_instances_use_the_cartesian_product() {
        let plan = planner(vec![
            CollectionInput { input_index: 0, collection: collection(1, 11, &[1, 2]) },
            CollectionInput { input_index: 1, collection: collection(2, 11, &[3, 4, 5]) },
        ]);
        let invocations: Vec<_> = plan.collect();

        assert_eq!(invocations.len(), 6);
        assert!(invocations.iter().all(|invocation|
            match (invocation.inputs[0], invocation.inputs[1]) {
                (
                    InputBinding::CollectionMember { occurrence: left, .. },
                    InputBinding::CollectionMember { occurrence: right, .. },
                ) => left != right,
                _ => false,
            }
        ));
    }

    #[test]
    fn zero_collection_dimensions_produce_one_ordinary_logical_invocation() {
        let plan = InvocationPlanner::new(
            LogicalInvocationId(4),
            77,
            None,
            None,
            vec![InputBinding::Occurrence {
                input_index: 0,
                occurrence: occurrence(90),
            }],
            vec![],
        ).unwrap();
        let invocations: Vec<_> = plan.collect();

        assert_eq!(invocations.len(), 1);
        assert_eq!(invocations[0].id, LogicalInvocationId(4));
        assert_eq!(invocations[0].expansion_group, None);
    }

    #[test]
    fn planner_rejects_duplicate_occurrences_across_inputs() {
        let result = InvocationPlanner::new(
            LogicalInvocationId(0),
            77,
            None,
            Some(ExpansionGroupId(1)),
            vec![InputBinding::Occurrence {
                input_index: 2,
                occurrence: occurrence(5),
            }],
            vec![CollectionInput {
                input_index: 0,
                collection: collection(1, 11, &[5, 6]),
            }],
        );
        assert_eq!(
            result.unwrap_err(),
            InvocationPlanError::DuplicateMemberOccurrenceAcrossInputs(occurrence(5))
        );
    }

    #[test]
    fn planner_rejects_invocation_id_range_overflow() {
        let result = InvocationPlanner::new(
            LogicalInvocationId(u64::MAX),
            77,
            None,
            Some(ExpansionGroupId(1)),
            vec![],
            vec![CollectionInput {
                input_index: 0,
                collection: collection(1, 11, &[1, 2]),
            }],
        );
        assert_eq!(result.unwrap_err(), InvocationPlanError::InvocationIdRangeOverflow);
    }


    #[test]
    fn zip_pairs_members_by_position() {
        let plan: Vec<_> = InvocationPlanner::new(
            LogicalInvocationId(0),
            77,
            Some(ExpansionExpr::Zip(vec![ExpansionExpr::Input(0), ExpansionExpr::Input(1)])),
            Some(ExpansionGroupId(1)),
            vec![],
            vec![
                CollectionInput { input_index: 0, collection: collection(1, 11, &[1, 2, 3]) },
                CollectionInput { input_index: 1, collection: collection(2, 12, &[4, 5, 6]) },
            ],
        ).unwrap().collect();
        assert_eq!(plan.len(), 3);
        let pairs: Vec<Vec<u64>> = plan.iter()
            .map(|invocation| invocation.inputs.iter().filter_map(|input| match input {
                InputBinding::CollectionMember { occurrence, .. } => Some(occurrence.0),
                _ => None,
            }).collect())
            .collect();
        assert_eq!(pairs, [[1, 4], [2, 5], [3, 6]]);
    }

    #[test]
    fn zip_rejects_collections_of_different_sizes() {
        let result = InvocationPlanner::new(
            LogicalInvocationId(0),
            77,
            Some(ExpansionExpr::Zip(vec![ExpansionExpr::Input(0), ExpansionExpr::Input(1)])),
            Some(ExpansionGroupId(1)),
            vec![],
            vec![
                CollectionInput { input_index: 0, collection: collection(1, 11, &[1, 2]) },
                CollectionInput { input_index: 1, collection: collection(2, 12, &[3]) },
            ],
        );
        assert!(matches!(result, Err(InvocationPlanError::ZipSizeMismatch)));
    }

}
