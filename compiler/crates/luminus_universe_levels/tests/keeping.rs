//! The facts a check keeps, through their public interface, with the
//! ranks a proposer uses.

use std::sync::Arc;

use luminus_structures::{GrowingStack, Stacks};
use luminus_terms::{Block, Levels, Member, OneKind, Place, Site, TermBuilder, Variance};
use luminus_universe_levels::{Keeping, LeastRanks, Wrong};

const STEPS: u64 = 1 << 20;

fn keeping<'s>() -> Keeping<'s> {
    let stack = GrowingStack::new(1 << 20, Stacks::default());
    Keeping::new(STEPS, stack, Box::new(LeastRanks::new(STEPS)))
}

/// Sites of a block in work, which the facts name and never read.
fn sites(count: usize) -> Vec<Site> {
    let mut builder = TermBuilder::new();
    (0..count).map(|_| builder.site()).collect()
}

/// A block whose one member is a definition whose type is a sort, at a
/// site that stands invariant: a mention of the member reads the level
/// of that site. The member and the site.
fn block() -> (Arc<Block>, Member, Site) {
    let mut builder = TermBuilder::new();
    let site = builder.site();
    let member = builder.reserve();
    let type_ = builder.sort(None, Some(site));
    let body = builder.sort(None, None);
    builder.define(member, type_, body);
    let mut block = builder.freeze().expect("the block freezes");
    let place = Place {
        variance: Variance::Invariant,
        called: false,
    };
    block.set_levels(Levels::new(
        Vec::new(),
        Vec::new(),
        &[],
        Vec::new(),
        vec![Some(place)],
    ));
    (Arc::new(block), member, site)
}

#[test]
fn a_cycle_is_refused() -> Result<(), Wrong> {
    let mut facts = keeping();
    let [a, b, c] = sites(3)[..] else {
        unreachable!()
    };
    assert!(facts.fact(Some(&[a]), 1, Some(&[b]))?);
    assert!(facts.fact(Some(&[b]), 0, Some(&[c]))?);
    // `c <= a` closes `a + 1 <= b <= c <= a`.
    assert!(!facts.fact(Some(&[c]), 0, Some(&[a]))?);
    assert_eq!(facts.blamed(), Some(a));
    // Nothing of the fact refused is kept: `c + 1 <= a` is refused too,
    // and `a <= c` stands.
    assert!(!facts.fact(Some(&[c]), 1, Some(&[a]))?);
    assert!(facts.fact(Some(&[a]), 0, Some(&[c]))?);
    // Above the lowest level and at most it.
    assert!(!facts.fact(Some(&[b]), 0, None)?);
    Ok(())
}

#[test]
fn a_link_makes_two_paths_one() -> Result<(), Wrong> {
    let (read, member, sort) = block();
    let mut facts = keeping();
    let [left, right] = sites(2)[..] else {
        unreachable!()
    };
    facts.mentions(left, &read);
    facts.mentions(right, &read);
    // Before the link, the sort under one mention may stand above the
    // same sort under the other.
    let before = facts.mark();
    assert!(facts.fact(Some(&[left, sort]), 1, Some(&[right, sort]))?);
    facts.back(before);
    assert!(facts.link(&[left], &[right], OneKind::Mentions, member)?);
    assert!(!facts.fact(Some(&[left, sort]), 1, Some(&[right, sort]))?);
    assert!(!facts.fact(Some(&[right, sort]), 1, Some(&[left, sort]))?);
    assert!(facts.fact(Some(&[left, sort]), 0, Some(&[right, sort]))?);
    Ok(())
}

#[test]
fn a_link_is_refused_where_the_levels_cannot_be_one() -> Result<(), Wrong> {
    let (read, member, sort) = block();
    let mut facts = keeping();
    let [left, right] = sites(2)[..] else {
        unreachable!()
    };
    facts.mentions(left, &read);
    facts.mentions(right, &read);
    assert!(facts.fact(Some(&[left, sort]), 1, Some(&[right, sort]))?);
    assert!(!facts.link(&[left], &[right], OneKind::Mentions, member)?);
    assert_eq!(facts.blamed(), Some(left));
    Ok(())
}

#[test]
fn a_closed_sort_refuses_a_fact_its_fields_do_not_cover() -> Result<(), Wrong> {
    let mut facts = keeping();
    let [sort, first, second, other] = sites(4)[..] else {
        unreachable!()
    };
    facts.definable(&[sort]);
    assert!(facts.field(Some(&[first]), 0, &[sort]));
    assert!(facts.field(Some(&[second]), 1, &[sort]));
    // Open, the sort is the `max` of whatever is at most it.
    let open = facts.mark();
    assert!(facts.fact(Some(&[other]), 0, Some(&[sort]))?);
    facts.back(open);
    // Its `type` set apart in a block that keeps the site of the sort.
    let mut kept = vec![None; sort.index() + 1];
    kept[sort.index()] = Some(sort);
    facts.close(&kept);
    assert!(!facts.field(Some(&[other]), 0, &[sort]));
    assert!(facts.fact(Some(&[first]), 0, Some(&[sort]))?);
    assert!(facts.fact(Some(&[second]), 1, Some(&[sort]))?);
    assert!(facts.fact(None, 1, Some(&[sort]))?);
    assert!(!facts.fact(Some(&[second]), 2, Some(&[sort]))?);
    assert!(!facts.fact(Some(&[other]), 0, Some(&[sort]))?);
    assert_eq!(facts.blamed(), Some(sort));
    Ok(())
}

#[test]
fn going_back_forgets_what_an_attempt_added() -> Result<(), Wrong> {
    let mut facts = keeping();
    let [a, b] = sites(2)[..] else { unreachable!() };
    let attempt = facts.mark();
    assert!(facts.fact(Some(&[a]), 1, Some(&[b]))?);
    assert!(!facts.fact(Some(&[b]), 0, Some(&[a]))?);
    facts.back(attempt);
    assert_eq!(facts.blamed(), None);
    // What the attempt kept, and the ranks found with it, are forgotten.
    assert!(facts.fact(Some(&[b]), 1, Some(&[a]))?);
    assert!(!facts.fact(Some(&[a]), 0, Some(&[b]))?);
    Ok(())
}
