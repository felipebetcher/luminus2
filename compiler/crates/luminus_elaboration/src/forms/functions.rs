//! A function, read as its value or as its signature, and a block.

use luminus_rules::{Feature, Rules, Within};

use crate::Elaborating;
use crate::forms::node_kinds;

pub struct Functions;
impl Feature for Functions {}

node_kinds!(Functions: FunctionSignature, FunctionValue, BlockForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Functions, R>,
) -> Within<'w, Elaborating<'b>, Functions, impl Rules<'w, Elaborating<'b>>> {
    feature
}
