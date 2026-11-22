//! A name, `self` and `Type`.

use luminus_rules::{Feature, Rules, Within};

use crate::Elaborating;
use crate::forms::node_kinds;

pub struct Mentions;
impl Feature for Mentions {}

node_kinds!(Mentions: NameForm, SelfValueForm, SortForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Mentions, R>,
) -> Within<'w, Elaborating<'b>, Mentions, impl Rules<'w, Elaborating<'b>>> {
    feature
}
