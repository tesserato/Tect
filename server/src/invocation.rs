//! Runtime invocation planning primitives.
//!
//! The architecture analyzer can estimate expansion sizes, but concrete
//! invocations require collection member occurrence IDs supplied by a host.
//! This module materializes those invocation records without executing
//! components or changing the Tect source language.

use std::collections::HashSet;

pub type CollectionId = u64;
pub type InvocationId = u64;

/// One runtime collection instance produced by one producer invocation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CollectionInstance {
    pub id: CollectionId,
    pub producer_invocation_id: InvocationId,
    pub producer_function_uid: u32,
    pub branch_index: usize,
    pub artifact_uid: u32,
    /// Concrete runtime token occurrence IDs belonging to this instance.
    pub members: Vec<u32>,
}

/// One contract input bound to a concrete runtime token occurrence.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundInput {
    pub input_index: usize,
    pub token_occurrence_id: u32,
}

/// A collection instance assigned to one collection-derived function input.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CollectionInput {
    pub input_index: usize,
    pub collection: CollectionInstance,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InvocationStatus {
    Pending,
    Running,
    Completed,
    Blocked,
    Failed,
}

/// One concrete execution record. Function definitions remain static and may
/// be referenced by many independent invocation records.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Invocation {
    pub id: InvocationId,
    pub function_uid: u32,
    /// Sorted by the input position in the function contract.
    pub inputs: Vec<BoundInput>,
    pub parent: Option<InvocationId>,
    /// Unique collection instances contributing to this invocation.
    pub collection_context: Vec<CollectionId>,
    pub status: InvocationStatus,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvocationPlanError {
    DuplicateInputIndex(usize),
    DuplicateOrdinaryOccurrence(u32),
    DuplicateCollectionId(CollectionId),
    DuplicateMemberOccurrenceAcrossInputs(u32),
    DuplicateMemberWithinCollection {
        collection_id: CollectionId,
        occurrence_id: u32,
    },
}

/// Lazy Cartesian product over token occurrence IDs.
///
/// The iterator stores one index per dimension and does not allocate all
/// combinations. An empty dimension yields no combinations; zero dimensions
/// yield one empty combination.
#[derive(Debug)]
struct CartesianProduct {
    dimensions: Vec<Vec<u32>>,
    indices: Vec<usize>,
    started: bool,
    exhausted: bool,
}

impl CartesianProduct {
    fn new(dimensions: Vec<Vec<u32>>) -> Self {
        let exhausted = dimensions.iter().any(Vec::is_empty);
        let indices = vec![0; dimensions.len()];
        Self {
            dimensions,
            indices,
            started: false,
            exhausted,
        }
    }

    fn advance(&mut self) -> bool {
        for position in (0..self.indices.len()).rev() {
            self.indices[position] += 1;
            if self.indices[position] < self.dimensions[position].len() {
                for reset in position + 1..self.indices.len() {
                    self.indices[reset] = 0;
                }
                return true;
            }
        }
        false
    }
}

impl Iterator for CartesianProduct {
    type Item = Vec<u32>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.exhausted {
            return None;
        }

        if self.started {
            if !self.advance() {
                self.exhausted = true;
                return None;
            }
        } else {
            self.started = true;
        }

        Some(
            self.dimensions
                .iter()
                .zip(&self.indices)
                .map(|(dimension, index)| dimension[*index])
                .collect(),
        )
    }
}

/// Lazily creates one invocation for each valid Cartesian input combination.
///
/// The constructor validates that collection instances and member occurrence IDs
/// are disjoint across input dimensions. This preserves Tect's distinct-token
/// matching rule while keeping the Cartesian iterator simple and lazy.
#[derive(Debug)]
pub struct InvocationPlanner {
    function_uid: u32,
    ordinary_inputs: Vec<BoundInput>,
    collection_inputs: Vec<CollectionInput>,
    collection_context: Vec<CollectionId>,
    combinations: CartesianProduct,
    next_id: Option<InvocationId>,
    parent: Option<InvocationId>,
}

impl InvocationPlanner {
    pub fn new(
        start_id: InvocationId,
        function_uid: u32,
        parent: Option<InvocationId>,
        mut ordinary_inputs: Vec<BoundInput>,
        mut collection_inputs: Vec<CollectionInput>,
    ) -> Result<Self, InvocationPlanError> {
        let mut input_indices = HashSet::new();
        let mut ordinary_occurrences = HashSet::new();

        ordinary_inputs.sort_by_key(|input| input.input_index);
        for input in &ordinary_inputs {
            if !input_indices.insert(input.input_index) {
                return Err(InvocationPlanError::DuplicateInputIndex(input.input_index));
            }
            if !ordinary_occurrences.insert(input.token_occurrence_id) {
                return Err(InvocationPlanError::DuplicateOrdinaryOccurrence(
                    input.token_occurrence_id,
                ));
            }
        }

        collection_inputs.sort_by_key(|input| input.input_index);
        let mut collection_ids = HashSet::new();
        let mut all_occurrences = ordinary_occurrences.clone();
        for input in &collection_inputs {
            if !input_indices.insert(input.input_index) {
                return Err(InvocationPlanError::DuplicateInputIndex(input.input_index));
            }
            if !collection_ids.insert(input.collection.id) {
                return Err(InvocationPlanError::DuplicateCollectionId(input.collection.id));
            }
            let mut members = HashSet::new();
            for occurrence_id in &input.collection.members {
                if !members.insert(*occurrence_id) {
                    return Err(InvocationPlanError::DuplicateMemberWithinCollection {
                        collection_id: input.collection.id,
                        occurrence_id: *occurrence_id,
                    });
                }
                if !all_occurrences.insert(*occurrence_id) {
                    return Err(InvocationPlanError::DuplicateMemberOccurrenceAcrossInputs(
                        *occurrence_id,
                    ));
                }
            }
        }

        let mut seen_contexts = HashSet::new();
        let collection_context = collection_inputs
            .iter()
            .filter_map(|input| {
                seen_contexts
                    .insert(input.collection.id)
                    .then_some(input.collection.id)
            })
            .collect();
        let dimensions = collection_inputs
            .iter()
            .map(|input| input.collection.members.clone())
            .collect();

        Ok(Self {
            function_uid,
            ordinary_inputs,
            collection_inputs,
            collection_context,
            combinations: CartesianProduct::new(dimensions),
            next_id: Some(start_id),
            parent,
        })
    }
}

impl Iterator for InvocationPlanner {
    type Item = Invocation;

    fn next(&mut self) -> Option<Self::Item> {
        let invocation_id = self.next_id?;

        if let Some(combination) = self.combinations.next() {
            let mut inputs = self.ordinary_inputs.clone();
            inputs.extend(
                self.collection_inputs
                    .iter()
                    .zip(combination)
                    .map(|(collection_input, occurrence_id)| BoundInput {
                        input_index: collection_input.input_index,
                        token_occurrence_id: occurrence_id,
                    }),
            );
            inputs.sort_by_key(|input| input.input_index);

            self.next_id = invocation_id.checked_add(1);
            return Some(Invocation {
                id: invocation_id,
                function_uid: self.function_uid,
                inputs,
                parent: self.parent,
                collection_context: self.collection_context.clone(),
                status: InvocationStatus::Pending,
            });
        }

        self.next_id = None;
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn collection(id: u64, artifact_uid: u32, members: &[u32]) -> CollectionInstance {
        CollectionInstance {
            id,
            producer_invocation_id: id + 100,
            producer_function_uid: artifact_uid + 1000,
            branch_index: 0,
            artifact_uid,
            members: members.to_vec(),
        }
    }

    #[test]
    fn plans_cartesian_product_for_two_collection_inputs() {
        let planner = InvocationPlanner::new(
            10,
            77,
            None,
            vec![],
            vec![
                CollectionInput { input_index: 0, collection: collection(1, 11, &[1, 2, 3]) },
                CollectionInput { input_index: 1, collection: collection(2, 12, &[4, 5, 6, 7]) },
            ],
        ).unwrap();
        let invocations: Vec<_> = planner.collect();

        assert_eq!(invocations.len(), 12);
        assert_eq!(invocations[0].inputs, vec![
            BoundInput { input_index: 0, token_occurrence_id: 1 },
            BoundInput { input_index: 1, token_occurrence_id: 4 },
        ]);
        assert_eq!(invocations[11].inputs, vec![
            BoundInput { input_index: 0, token_occurrence_id: 3 },
            BoundInput { input_index: 1, token_occurrence_id: 7 },
        ]);
        assert_eq!(invocations.first().unwrap().id, 10);
        assert_eq!(invocations.last().unwrap().id, 21);
    }

    #[test]
    fn empty_collection_produces_no_invocations() {
        let planner = InvocationPlanner::new(
            0,
            77,
            None,
            vec![],
            vec![CollectionInput {
                input_index: 0,
                collection: collection(1, 11, &[]),
            }],
        ).unwrap();

        assert_eq!(planner.count(), 0);
    }

    #[test]
    fn ordinary_inputs_are_reused_for_each_combination() {
        let planner = InvocationPlanner::new(
            0,
            77,
            Some(9),
            vec![BoundInput { input_index: 2, token_occurrence_id: 90 }],
            vec![CollectionInput {
                input_index: 0,
                collection: collection(1, 11, &[1, 2]),
            }],
        ).unwrap();
        let invocations: Vec<_> = planner.collect();

        assert_eq!(invocations.len(), 2);
        assert_eq!(invocations[0].inputs, vec![
            BoundInput { input_index: 0, token_occurrence_id: 1 },
            BoundInput { input_index: 2, token_occurrence_id: 90 },
        ]);
        assert_eq!(invocations[1].parent, Some(9));
        assert_eq!(invocations[0].collection_context, vec![1]);
    }

    #[test]
    fn one_collection_instance_cannot_fill_two_collection_dimensions() {
        let shared = collection(1, 11, &[1, 2, 3]);
        let result = InvocationPlanner::new(
            0,
            77,
            None,
            vec![],
            vec![
                CollectionInput { input_index: 0, collection: shared.clone() },
                CollectionInput { input_index: 1, collection: shared },
            ],
        );

        assert_eq!(result.unwrap_err(), InvocationPlanError::DuplicateCollectionId(1));
    }

    #[test]
    fn distinct_collection_instances_use_the_cartesian_product() {
        let planner = InvocationPlanner::new(
            0,
            77,
            None,
            vec![],
            vec![
                CollectionInput { input_index: 0, collection: collection(1, 11, &[1, 2]) },
                CollectionInput { input_index: 1, collection: collection(2, 11, &[3, 4, 5]) },
            ],
        ).unwrap();
        let invocations: Vec<_> = planner.collect();

        assert_eq!(invocations.len(), 6);
        assert!(invocations.iter().all(|invocation|
            invocation.inputs[0].token_occurrence_id !=
                invocation.inputs[1].token_occurrence_id
        ));
    }

    #[test]
    fn independent_consumers_get_independent_invocation_ids() {
        let input = CollectionInput {
            input_index: 0,
            collection: collection(1, 11, &[1, 2]),
        };
        let first: Vec<_> = InvocationPlanner::new(0, 77, None, vec![], vec![input.clone()])
            .unwrap().collect();
        let second: Vec<_> = InvocationPlanner::new(2, 88, None, vec![], vec![input])
            .unwrap().collect();

        assert_eq!(first.len(), 2);
        assert_eq!(second.len(), 2);
        assert_eq!(first[0].function_uid, 77);
        assert_eq!(second[0].function_uid, 88);
        assert_eq!(first[0].collection_context, second[0].collection_context);
    }

    #[test]
    fn zero_collection_dimensions_produce_one_ordinary_invocation() {
        let planner = InvocationPlanner::new(
            4,
            77,
            None,
            vec![BoundInput { input_index: 0, token_occurrence_id: 90 }],
            vec![],
        ).unwrap();
        let invocations: Vec<_> = planner.collect();

        assert_eq!(invocations.len(), 1);
        assert_eq!(invocations[0].id, 4);
    }
}
