//! The contract of a function: what it takes, how the inputs combine and what it can return.
//!
//! The fingerprint of the contract changes exactly when code written against the old contract
//! needs a second look. Documentation and explicit `next` targets are not part of it.

use crate::combine::ExpansionExpr;
use crate::models::{hash_name, Cardinality, Function, Token};

fn render_token(token: &Token) -> String {
    match token.cardinality {
        Cardinality::Unitary => token.kind.name().to_string(),
        Cardinality::Collection => format!("[{}]", token.kind.name()),
    }
}

fn render_tokens(tokens: &[Token]) -> String {
    tokens.iter().map(render_token).collect::<Vec<_>>().join(",")
}

fn render_expression(expression: &ExpansionExpr) -> String {
    let join = |operands: &[ExpansionExpr], operator: &str| {
        let parts: Vec<String> = operands.iter().map(render_expression).collect();
        format!("({})", parts.join(operator))
    };
    match expression {
        ExpansionExpr::Input(index) => index.to_string(),
        ExpansionExpr::Product(operands) => join(operands, "*"),
        ExpansionExpr::Zip(operands) => join(operands, "~"),
    }
}

/// The canonical text the fingerprint is taken from.
pub fn canonical(function: &Function) -> String {
    let expansion: String = function
        .expansion
        .iter()
        .map(|expression| format!(";{}", render_expression(expression)))
        .collect();
    let branches: Vec<String> = function.produces.iter().map(|branch| render_tokens(branch)).collect();
    format!(
        "{}({}){}->{}",
        function.name,
        render_tokens(&function.consumes),
        expansion,
        branches.join("|")
    )
}

/// Eight hexadecimal digits identifying the contract.
pub fn fingerprint(function: &Function) -> String {
    format!("{:08x}", hash_name(&canonical(function)))
}
