//! The congruence closure: what it merges, the contradictions it finds,
//! the pairs of numbers it asks, and explanations that a replay of their
//! steps accepts.

use luminus_decision_procedures::closure::{
    By, CastNode, Closed, Closure, Conflict, Constructor, Head, HeadForm, Node, Position, Step,
};

const BUDGET: u64 = 10_000;

fn function(closure: &mut Closure, positions: &[Position]) -> Head {
    closure.head(HeadForm {
        positions: positions.to_vec(),
        constructor: None,
    })
}

fn constructor(closure: &mut Closure, of: u32, number: u32, fields: usize) -> Head {
    closure.head(HeadForm {
        positions: vec![Position::Compared { number: false }; fields],
        constructor: Some(Constructor {
            of,
            number: luminus_terms::ConstructorNumber::of_raw(number),
            fields: vec![true; fields],
            taken_apart: vec![true; fields],
        }),
    })
}

const COMPARED: Position = Position::Compared { number: false };

/// Replays each step against the closure's nodes, as the rules that read
/// the term written from them would: each proves its left equal to its
/// right from what it names.
fn replay(closure: &Closure, steps: &[Step]) {
    for (place, step) in steps.iter().enumerate() {
        let named = |at: u32| {
            assert!((at as usize) < place, "a step names an earlier one");
            &steps[at as usize]
        };
        match &step.by {
            By::Given(given) => {
                assert_eq!(closure.given(*given), (step.left, step.right));
            }
            By::Symmetry(at) => {
                let before = named(*at);
                assert_eq!((before.right, before.left), (step.left, step.right));
            }
            By::Transitivity(first, second) => {
                let (first, second) = (named(*first), named(*second));
                assert_eq!(first.left, step.left);
                assert_eq!(first.right, second.left);
                assert_eq!(second.right, step.right);
            }
            By::Congruence(proofs) => {
                assert!(!proofs.is_empty(), "a congruence names a step");
                let (head, left) = closure.applied(step.left).expect("a call");
                let (other, right) = closure.applied(step.right).expect("a call");
                assert_eq!(head, other);
                let form = closure.head_form(head);
                for (position, kind) in form.positions.iter().enumerate() {
                    let proof = proofs.iter().find(|(at, _)| *at as usize == position);
                    match (kind, proof) {
                        (Position::Compared { .. }, Some((_, at))) => {
                            let at = named(*at);
                            assert_eq!((at.left, at.right), (left[position], right[position]));
                        }
                        // At a cast position, the step proves the left
                        // argument cast equal to the right one.
                        (Position::Cast { .. }, Some((_, at))) => {
                            assert_eq!(named(*at).right, right[position]);
                        }
                        (Position::Skipped, None) => {}
                        (_, None) => assert_eq!(left[position], right[position]),
                        (_, Some(_)) => panic!("a proof at a position not compared"),
                    }
                }
            }
            By::Converts => {
                let (head, left) = closure.applied(step.left).expect("a call");
                let (other, right) = closure.applied(step.right).expect("a call");
                assert_eq!(head, other);
                for (position, kind) in closure.head_form(head).positions.iter().enumerate() {
                    if *kind != Position::Skipped {
                        assert_eq!(left[position], right[position]);
                    }
                }
            }
            By::CastOfCall { call, fixed, then } => {
                let (head, from) = closure.applied(step.left).expect("a call");
                let (other, to) = closure.applied(*call).expect("a call");
                assert_eq!(head, other);
                for position in 0..from.len() {
                    match fixed.iter().find(|(at, _)| *at as usize == position) {
                        Some((_, at)) => {
                            assert_eq!(
                                closure.head_form(head).positions[position],
                                Position::Fixed
                            );
                            let at = named(*at);
                            assert_eq!((at.left, at.right), (from[position], to[position]));
                        }
                        None => assert_eq!(from[position], to[position]),
                    }
                }
                match then {
                    Some(at) => {
                        let at = named(*at);
                        assert_eq!((at.left, at.right), (*call, step.right));
                    }
                    None => assert_eq!(*call, step.right),
                }
            }
            By::Field { step: at, position } => {
                let at = named(*at);
                let (head, left) = closure.applied(at.left).expect("a call");
                let (other, right) = closure.applied(at.right).expect("a call");
                assert_eq!(head, other);
                assert!(closure.head_form(head).constructor.is_some());
                assert_eq!(left[*position as usize], step.left);
                assert_eq!(right[*position as usize], step.right);
            }
        }
    }
}

fn proved(closure: &Closure, left: Node, right: Node) {
    let (steps, last) = closure.explain(left, right).expect("one class");
    replay(closure, &steps);
    let last = &steps[last as usize];
    assert_eq!((last.left, last.right), (left, right));
}

#[test]
fn transitivity_and_symmetry() {
    let mut closure = Closure::new();
    let [a, b, c, d] = [(); 4].map(|()| closure.leaf());
    closure.equation(a, b);
    closure.equation(c, b);
    closure.equation(c, d);
    assert!(matches!(closure.close(BUDGET), Closed::Consistent));
    assert!(closure.equal(a, d));
    proved(&closure, a, d);
    proved(&closure, d, a);
}

#[test]
fn congruence_of_calls() {
    let mut closure = Closure::new();
    let f = function(&mut closure, &[COMPARED, COMPARED]);
    let [a, b, c, d] = [(); 4].map(|()| closure.leaf());
    let left = closure.apply(f, &[a, c]);
    let right = closure.apply(f, &[b, d]);
    closure.equation(a, b);
    closure.equation(d, c);
    assert!(matches!(closure.close(BUDGET), Closed::Consistent));
    assert!(closure.equal(left, right));
    proved(&closure, left, right);
}

#[test]
fn nested_congruence() {
    // f(g(a)) == f(g(b)) from a == b, and g(g(a)) == a gives g^5(a) == g(a).
    let mut closure = Closure::new();
    let g = function(&mut closure, &[COMPARED]);
    let a = closure.leaf();
    let mut powers = vec![a];
    for _ in 0..5 {
        let next = closure.apply(g, &[*powers.last().unwrap()]);
        powers.push(next);
    }
    closure.equation(powers[2], a);
    assert!(matches!(closure.close(BUDGET), Closed::Consistent));
    assert!(closure.equal(powers[5], powers[1]));
    assert!(!closure.equal(powers[1], a));
    proved(&closure, powers[5], powers[1]);
    proved(&closure, powers[4], a);
}

#[test]
fn a_call_cast_along_a_fixed_position() {
    // `G(T, x: P(T))` and a call `f(n)` whose result reads `n`: `G(P(r),
    // f(r))` and `G(P(m), f(m'))` are one where `r == m` and `f(m) ==
    // f(m')`, the cast of `f(r)` read as `f(m)`.
    let mut closure = Closure::new();
    let p = function(&mut closure, &[COMPARED]);
    let f = function(&mut closure, &[Position::Fixed]);
    let g = function(&mut closure, &[COMPARED, Position::Cast { reads: vec![0] }]);
    let [r, m, n] = [(); 3].map(|()| closure.leaf());
    let (of_r, of_m) = (closure.apply(p, &[r]), closure.apply(p, &[m]));
    let (call_r, call_m, call_n) = (
        closure.apply(f, &[r]),
        closure.apply(f, &[m]),
        closure.apply(f, &[n]),
    );
    let left = closure.apply(g, &[of_r, call_r]);
    let right = closure.apply(g, &[of_m, call_n]);
    closure.cast_congruence(left, right, vec![(1, CastNode::Call(call_m))]);
    closure.equation(call_m, call_n);
    assert!(matches!(closure.close(BUDGET), Closed::Consistent));
    // The two fixed arguments are not one yet.
    assert!(!closure.equal(left, right));
    closure.equation(r, m);
    assert!(matches!(closure.close(BUDGET), Closed::Consistent));
    assert!(closure.equal(left, right));
    proved(&closure, left, right);
}

#[test]
fn fixed_and_skipped_positions() {
    let mut closure = Closure::new();
    let f = function(
        &mut closure,
        &[Position::Fixed, COMPARED, Position::Skipped],
    );
    let [t, u, a, b, p, q] = [(); 6].map(|()| closure.leaf());
    let one = closure.apply(f, &[t, a, p]);
    let two = closure.apply(f, &[t, b, q]);
    let three = closure.apply(f, &[u, b, q]);
    closure.equation(a, b);
    closure.equation(t, u);
    assert!(matches!(closure.close(BUDGET), Closed::Consistent));
    assert!(closure.equal(one, two));
    // A fixed argument is compared as the node it is.
    assert!(!closure.equal(two, three));
    proved(&closure, one, two);
}

#[test]
fn constructors_taken_apart() {
    let mut closure = Closure::new();
    let pair = constructor(&mut closure, 0, 0, 2);
    let [a, b, c, d] = [(); 4].map(|()| closure.leaf());
    let left = closure.apply(pair, &[a, b]);
    let right = closure.apply(pair, &[c, d]);
    let x = closure.leaf();
    closure.equation(x, left);
    closure.equation(right, x);
    assert!(matches!(closure.close(BUDGET), Closed::Consistent));
    assert!(closure.equal(a, c));
    assert!(closure.equal(b, d));
    proved(&closure, a, c);
    proved(&closure, d, b);
}

#[test]
fn constructors_disjoint() {
    let mut closure = Closure::new();
    let nil = constructor(&mut closure, 0, 0, 0);
    let prepend = constructor(&mut closure, 0, 1, 2);
    let [head, tail, x] = [(); 3].map(|()| closure.leaf());
    let empty = closure.apply(nil, &[]);
    let full = closure.apply(prepend, &[head, tail]);
    closure.equation(x, full);
    closure.equation(empty, x);
    let Closed::Contradiction(Conflict::Disjoint(one, other)) = closure.close(BUDGET) else {
        panic!("two constructors of one type meet");
    };
    proved(&closure, one, other);
}

#[test]
fn a_difference_met() {
    let mut closure = Closure::new();
    let f = function(&mut closure, &[COMPARED]);
    let [a, b] = [(); 2].map(|()| closure.leaf());
    let fa = closure.apply(f, &[a]);
    let fb = closure.apply(f, &[b]);
    let place = closure.difference(fa, fb);
    closure.equation(a, b);
    let Closed::Contradiction(Conflict::Differs(found)) = closure.close(BUDGET) else {
        panic!("the sides of a difference meet");
    };
    assert_eq!(found, place);
    proved(&closure, fa, fb);
}

#[test]
fn an_exclusion_met() {
    // s is no `.Successor(_)`, s == t, t == .Successor(k).
    let mut closure = Closure::new();
    let successor = constructor(&mut closure, 0, 1, 1);
    let [s, t, k] = [(); 3].map(|()| closure.leaf());
    let of_k = closure.apply(successor, &[k]);
    let place = closure.excluded(s, 0, luminus_terms::ConstructorNumber::of_raw(1));
    closure.equation(s, t);
    closure.equation(t, of_k);
    let Closed::Contradiction(Conflict::Excluded(found, call)) = closure.close(BUDGET) else {
        panic!("a value of an excluded constructor");
    };
    assert_eq!((found, call), (place, of_k));
    assert_eq!(closure.exclusion_given(found), s);
    proved(&closure, s, of_k);
}

#[test]
fn an_exclusion_of_another_constructor() {
    // s is no `.Zero`, s == .Successor(k): nothing contradicts.
    let mut closure = Closure::new();
    let successor = constructor(&mut closure, 0, 1, 1);
    let [s, k] = [(); 2].map(|()| closure.leaf());
    let of_k = closure.apply(successor, &[k]);
    closure.excluded(s, 0, luminus_terms::ConstructorNumber::of_raw(0));
    closure.equation(s, of_k);
    assert!(matches!(closure.close(BUDGET), Closed::Consistent));
}

#[test]
fn a_cycle() {
    // x == .Successor(y), y == .Successor(x).
    let mut closure = Closure::new();
    let successor = constructor(&mut closure, 0, 1, 1);
    let [x, y] = [(); 2].map(|()| closure.leaf());
    let of_y = closure.apply(successor, &[y]);
    let of_x = closure.apply(successor, &[x]);
    closure.equation(x, of_y);
    closure.equation(y, of_x);
    let Closed::Contradiction(Conflict::Cycle(cycle)) = closure.close(BUDGET) else {
        panic!("a value is not its own part");
    };
    assert_eq!(cycle.len(), 2);
    for (at, &(node, position)) in cycle.iter().enumerate() {
        let (_, arguments) = closure.applied(node).expect("a constructor");
        let next = cycle[(at + 1) % cycle.len()].0;
        assert!(closure.equal(arguments[position as usize], next));
    }
}

#[test]
fn no_cycle_through_a_function() {
    let mut closure = Closure::new();
    let successor = constructor(&mut closure, 0, 1, 1);
    let f = function(&mut closure, &[COMPARED]);
    let x = closure.leaf();
    let fx = closure.apply(f, &[x]);
    let of_fx = closure.apply(successor, &[fx]);
    closure.equation(x, of_fx);
    assert!(matches!(closure.close(BUDGET), Closed::Consistent));
}

#[test]
fn numbers_asked_of_calls_that_agree_elsewhere() {
    let mut closure = Closure::new();
    let at = function(
        &mut closure,
        &[COMPARED, Position::Compared { number: true }],
    );
    let [items, others, i, j, k] = [(); 5].map(|()| closure.leaf());
    let one = closure.apply(at, &[items, i]);
    let two = closure.apply(at, &[others, j]);
    let three = closure.apply(at, &[others, k]);
    closure.equation(items, others);
    assert!(matches!(closure.close(BUDGET), Closed::Consistent));
    let asked = closure.numbers_asked();
    assert_eq!(asked.len(), 3);
    // The arithmetic decides i == j: given back, the calls are one.
    closure.equation(i, j);
    assert!(matches!(closure.close(BUDGET), Closed::Consistent));
    assert!(closure.equal(one, two));
    assert!(!closure.equal(one, three));
    proved(&closure, one, two);
}

#[test]
fn the_budget_only_refuses() {
    let mut closure = Closure::new();
    let leaves: Vec<Node> = (0..10).map(|_| closure.leaf()).collect();
    for pair in leaves.windows(2) {
        closure.equation(pair[0], pair[1]);
    }
    assert!(matches!(closure.close(3), Closed::Stopped));
    assert!(matches!(closure.close(BUDGET), Closed::Consistent));
    assert!(closure.equal(leaves[0], leaves[9]));
}

#[test]
fn a_long_chain_is_explained_in_a_loop() {
    // Each g^k(a) == g^k(b) from a == b, through a hundred thousand
    // levels: the explanation nests no deeper for it.
    let mut closure = Closure::new();
    let g = function(&mut closure, &[COMPARED]);
    let [a, b] = [(); 2].map(|()| closure.leaf());
    let (mut left, mut right) = (a, b);
    for _ in 0..100_000 {
        left = closure.apply(g, &[left]);
        right = closure.apply(g, &[right]);
    }
    closure.equation(a, b);
    assert!(matches!(closure.close(1_000_000), Closed::Consistent));
    let (steps, _) = closure.explain(left, right).expect("one class");
    assert!(steps.len() <= 100_002);
}
