//! The design as plugins see it.

use crate::combine::ExpansionExpr;
use crate::models::{Cardinality, Function, Kind, ProgramStructure, Token};
use tect_plugin::{Artifact, ArtifactKind, Expansion, GenerationModel, Group, Port};

fn port(token: &Token) -> Port {
    Port {
        artifact: token.kind.name().to_string(),
        collection: token.cardinality == Cardinality::Collection,
    }
}

fn expansion(expression: &ExpansionExpr) -> Expansion {
    match expression {
        ExpansionExpr::Input(index) => Expansion::Input(*index),
        ExpansionExpr::Product(operands) => Expansion::Product(operands.iter().map(expansion).collect()),
        ExpansionExpr::Zip(operands) => Expansion::Zip(operands.iter().map(expansion).collect()),
    }
}

fn function(function: &Function) -> tect_plugin::Function {
    tect_plugin::Function {
        name: function.name.clone(),
        group: function.group.as_ref().map(|group| group.name.clone()),
        docs: function.documentation.clone(),
        inputs: function.consumes.iter().map(port).collect(),
        expansion: function.expansion.iter().map(expansion).collect(),
        outputs: function.produces.iter().map(|branch| branch.iter().map(port).collect()).collect(),
        next: function
            .branch_next
            .iter()
            .map(|(branch, target)| (*branch, target.function_name.clone()))
            .collect(),
    }
}

/// The model of a design, sorted by name so that the same design always gives the same
/// request. The entry point is left out: it has no code.
pub fn from_structure(structure: &ProgramStructure) -> GenerationModel {
    let mut groups: Vec<Group> = structure
        .groups
        .values()
        .map(|group| Group { name: group.name.clone(), docs: group.documentation.clone() })
        .collect();
    groups.sort_by(|a, b| a.name.cmp(&b.name));

    let mut artifacts: Vec<Artifact> = structure
        .artifacts
        .values()
        .map(|kind| Artifact {
            name: kind.name().to_string(),
            kind: match kind {
                Kind::Constant(_) => ArtifactKind::Constant,
                Kind::Variable(_) => ArtifactKind::Variable,
                Kind::Error(_) => ArtifactKind::Error,
            },
            docs: kind.docs().map(str::to_string),
        })
        .collect();
    artifacts.sort_by(|a, b| a.name.cmp(&b.name));

    let mut functions: Vec<tect_plugin::Function> = structure
        .catalog
        .values()
        .filter(|candidate| structure.entrypoint.as_ref() != Some(&candidate.name))
        .map(|candidate| function(candidate))
        .collect();
    functions.sort_by(|a, b| a.name.cmp(&b.name));

    GenerationModel { groups, artifacts, functions }
}
