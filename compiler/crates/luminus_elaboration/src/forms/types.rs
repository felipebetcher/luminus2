//! A `type` read as the type of its former, a constructor read as its type, and `Self`.

use luminus_rules::{Feature, Rules, Within};

use crate::Elaborating;
use crate::forms::node_kinds;

pub struct Types;
impl Feature for Types {}

node_kinds!(Types: TypeSignature, ConstructorSignature, SelfTypeForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Types, R>,
) -> Within<'w, Elaborating<'b>, Types, impl Rules<'w, Elaborating<'b>>> {
    feature
}
