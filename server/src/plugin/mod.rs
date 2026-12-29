//! Code generation through language plugins.
//!
//! The core knows nothing about any language. It builds a [`model`] of the design, asks a
//! plugin (see [`host`]) for the code of each symbol, and places that code in files with
//! [`weave`], which never touches code that is already there. Every unit is placed under
//! a link tag, so generated code is linked to the design from the start.

pub mod host;
pub mod model;
pub mod run;
pub mod weave;
