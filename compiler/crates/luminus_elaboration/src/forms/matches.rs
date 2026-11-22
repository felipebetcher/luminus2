//! A `match`.

use luminus_rules::{Feature, Rules, Within};

use crate::Elaborating;
use crate::forms::node_kinds;

pub struct Matches;
impl Feature for Matches {}

node_kinds!(Matches: MatchForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Matches, R>,
) -> Within<'w, Elaborating<'b>, Matches, impl Rules<'w, Elaborating<'b>>> {
    feature
}
