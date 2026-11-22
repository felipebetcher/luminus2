//! An operand and its postfixes, and `.Name`.

use luminus_rules::{Feature, Rules, Within};

use crate::Elaborating;
use crate::forms::node_kinds;

pub struct Calls;
impl Feature for Calls {}

node_kinds!(Calls: OperandForm, ConstructorForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Calls, R>,
) -> Within<'w, Elaborating<'b>, Calls, impl Rules<'w, Elaborating<'b>>> {
    feature
}
