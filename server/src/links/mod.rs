//! Links between a design and the code that implements it.
//!
//! A link is a one-line comment tag above the code (see [`tag`]), optionally carrying a
//! fingerprint of the contract the code was written against (see [`contract`]).

pub mod accept;
pub mod check;
pub mod contract;
pub mod lsp;
pub mod rpc;
pub mod scan;
pub mod symbols;
pub mod tag;
