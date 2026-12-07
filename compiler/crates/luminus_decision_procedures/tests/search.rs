//! The search over problems written by hand as the rules read them:
//! `a <= b` is `b - a >= 0`, `a < b` is `b - a - 1 >= 0`, an equality two
//! facts, and `truncated_difference` an unknown with two guarded facts.
//! Every answer is read back: a certificate through the rules' check,
//! and a counterexample through `Problem::holds`.

use luminus_decision_procedures::{Answer, decide};
use luminus_rules::refutes;
use luminus_structures::{Integer, Rational};
use luminus_terms::arithmetic::{Form, Guarded, Problem};

const BUDGET: u64 = 10_000_000;

/// The operations a search of a test may make.
fn budget() -> u64 {
    BUDGET
}

fn form(constant: i64, terms: &[(u32, i64)]) -> Form {
    Form::of(
        Integer::from(constant),
        terms
            .iter()
            .map(|(unknown, coefficient)| (*unknown, Integer::from(*coefficient)))
            .collect(),
    )
}

/// `d = truncated_difference(a, b)`.
fn truncated(d: u32, a: u32, b: u32) -> [Guarded; 2] {
    [
        Guarded {
            guards: vec![form(0, &[(a, 1), (b, -1)])],
            terms: vec![
                form(0, &[(d, 1), (a, -1), (b, 1)]),
                form(0, &[(d, -1), (a, 1), (b, -1)]),
            ],
        },
        Guarded {
            guards: vec![form(-1, &[(a, -1), (b, 1)])],
            terms: vec![form(0, &[(d, -1)])],
        },
    ]
}

fn refuted(problem: &Problem) -> (usize, usize) {
    match decide(problem, &mut budget()) {
        Answer::Refuted(certificate) => {
            let refuted = refutes(problem, &certificate);
            assert!(refuted.is_ok(), "{refuted:?}\n{problem:?}\n{certificate:?}");
            (certificate.steps.len(), certificate.to_words().len())
        }
        other @ (Answer::Holds(_) | Answer::Stopped) => {
            panic!("expected a refutation of {problem:?}, found {other:?}")
        }
    }
}

fn holds(problem: &Problem) {
    match decide(problem, &mut budget()) {
        Answer::Holds(values) => assert!(problem.holds(&values), "{problem:?} {values:?}"),
        other @ (Answer::Refuted(_) | Answer::Stopped) => {
            panic!("expected a solution of {problem:?}, found {other:?}")
        }
    }
}

#[test]
fn a_fact_below_zero_is_refuted_on_its_own() {
    refuted(&Problem {
        unknowns: 0,
        facts: vec![form(-1, &[])],
        ..Problem::default()
    });
}

#[test]
fn a_less_than_b_and_b_less_than_a_is_refuted() {
    refuted(&Problem {
        unknowns: 2,
        facts: vec![form(-1, &[(1, 1), (0, -1)]), form(-1, &[(0, 1), (1, -1)])],
        ..Problem::default()
    });
}

#[test]
fn an_odd_multiple_of_two_is_refuted() {
    // 2x = 2y + 1.
    refuted(&Problem {
        unknowns: 2,
        facts: vec![form(-1, &[(0, 2), (1, -2)]), form(1, &[(0, -2), (1, 2)])],
        ..Problem::default()
    });
}

#[test]
fn a_gap_with_no_whole_point_is_refuted_by_branching() {
    // 1 <= 3x - 3y + 6z <= 2 holds over the rationals only, and so does
    // 2x + 2y = 3 + 4z... over two rows.
    refuted(&Problem {
        unknowns: 3,
        facts: vec![
            form(-1, &[(0, 2), (1, 3)]),
            form(1, &[(0, -2), (1, -3)]),
            form(-3, &[(0, 4), (1, 6), (2, 2)]),
            form(3, &[(0, -4), (1, -6), (2, -2)]),
        ],
        ..Problem::default()
    });
}

#[test]
fn a_difference_that_must_be_zero_is_refuted() {
    // a <= b, b <= a, a != b.
    refuted(&Problem {
        unknowns: 2,
        facts: vec![form(0, &[(1, 1), (0, -1)]), form(0, &[(0, 1), (1, -1)])],
        differences: vec![form(0, &[(0, 1), (1, -1)])],
        ..Problem::default()
    });
}

#[test]
fn a_counterexample_breaks_the_goal_and_meets_the_rest() {
    // a <= b does not give a < b.
    holds(&Problem {
        unknowns: 2,
        facts: vec![form(0, &[(1, 1), (0, -1)]), form(0, &[(0, 1), (1, -1)])],
        ..Problem::default()
    });
}

/// `d1 = truncated_difference(a, b1)`, `d2 = truncated_difference(d1,
/// b2)`, up to `links`: unknown 0 is `a`, 1 to `links` what is taken off,
/// and the rests follow, the last the unknown `2·links`.
fn chain(links: u32) -> Vec<Guarded> {
    let mut guarded = truncated(links + 1, 0, 1).to_vec();
    for step in 1..links {
        guarded.extend(truncated(links + 1 + step, links + step, 1 + step));
    }
    guarded
}

#[test]
fn a_chain_of_truncated_differences_takes_nothing_past_its_start() {
    for links in [5, 50] {
        // The last rest is above `a`: refuted.
        refuted(&Problem {
            unknowns: 2 * links + 1,
            facts: vec![form(-1, &[(2 * links, 1), (0, -1)])],
            guarded: chain(links),
            ..Problem::default()
        });
        // The last rest is below `a`: it may be.
        holds(&Problem {
            unknowns: 2 * links + 1,
            facts: vec![form(-1, &[(0, 1), (2 * links, -1)])],
            guarded: chain(links),
            ..Problem::default()
        });
    }
}

/// What a chain costs at a length and at twice it, to read with
/// `--ignored --nocapture`.
#[test]
#[ignore = "a measure, not a check"]
fn the_cost_of_a_chain() {
    for links in [25, 50, 100, 200, 400] {
        let problem = Problem {
            unknowns: 2 * links + 1,
            facts: vec![form(-1, &[(2 * links, 1), (0, -1)])],
            guarded: chain(links),
            ..Problem::default()
        };
        let start = std::time::Instant::now();
        let steps = refuted(&problem);
        let refuted_in = start.elapsed();
        let problem = Problem {
            facts: vec![form(-1, &[(0, 1), (2 * links, -1)])],
            ..problem
        };
        let start = std::time::Instant::now();
        holds(&problem);
        println!(
            "{links} links: refuted in {refuted_in:?} with {steps:?} steps and words; counterexample in {:?}",
            start.elapsed()
        );
    }
}

/// A source of numbers that is the same on every run.
struct Numbers(u64);

impl Numbers {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 33
    }

    fn between(&mut self, low: i64, high: i64) -> i64 {
        low + (self.next() % (high - low + 1) as u64) as i64
    }
}

/// Whether a problem has a solution with each unknown below `bound`.
fn solved_below(problem: &Problem, bound: i64) -> bool {
    let count = problem.unknowns as usize;
    let mut values = vec![0i64; count];
    loop {
        let whole: Vec<Integer> = values.iter().map(|value| Integer::from(*value)).collect();
        if problem.holds(
            &whole
                .iter()
                .cloned()
                .map(Rational::whole)
                .collect::<Vec<_>>(),
        ) {
            return true;
        }
        let mut place = 0;
        loop {
            if place == count {
                return false;
            }
            values[place] += 1;
            if values[place] < bound {
                break;
            }
            values[place] = 0;
            place += 1;
        }
    }
}

#[test]
fn small_problems_agree_with_a_search_of_every_value() {
    let mut numbers = Numbers(7);
    for _ in 0..400 {
        let unknowns = numbers.between(1, 3) as u32;
        let mut problem = Problem {
            unknowns,
            ..Problem::default()
        };
        // Every unknown at most 5, so the problem is bounded and a
        // search of every value below 6 is the whole answer.
        for unknown in 0..unknowns {
            problem.facts.push(form(5, &[(unknown, -1)]));
        }
        let random_form = |numbers: &mut Numbers| {
            let terms = (0..unknowns)
                .map(|unknown| (unknown, numbers.between(-3, 3)))
                .collect::<Vec<_>>();
            form(numbers.between(-6, 6), &terms)
        };
        for _ in 0..numbers.between(1, 4) {
            problem.facts.push(random_form(&mut numbers));
        }
        if numbers.between(0, 2) == 0 {
            problem.differences.push(random_form(&mut numbers));
        }
        if numbers.between(0, 2) == 0 {
            problem.guarded.push(Guarded {
                guards: vec![random_form(&mut numbers)],
                terms: vec![random_form(&mut numbers)],
            });
        }
        match decide(&problem, &mut budget()) {
            Answer::Refuted(certificate) => {
                let refuted = refutes(&problem, &certificate);
                assert!(refuted.is_ok(), "{refuted:?}\n{problem:?}");
                assert!(
                    !solved_below(&problem, 6),
                    "refuted, yet solved: {problem:?}"
                );
            }
            Answer::Holds(values) => assert!(problem.holds(&values), "{problem:?}"),
            Answer::Stopped => panic!("stopped on {problem:?}"),
        }
    }
}

#[test]
fn an_even_number_that_is_odd_is_refuted() {
    // x = 2y and x = 2z + 1, with nothing that bounds them: branch and
    // bound alone goes on for ever.
    refuted(&Problem {
        unknowns: 3,
        facts: vec![
            form(0, &[(0, 1), (1, -2)]),
            form(0, &[(0, -1), (1, 2)]),
            form(-1, &[(0, 1), (2, -2)]),
            form(1, &[(0, -1), (2, 2)]),
        ],
        ..Problem::default()
    });
}

#[test]
fn equations_with_no_whole_point_are_refuted_and_those_with_one_are_not() {
    // x = 3y + 1 and x = 3z + 2.
    refuted(&Problem {
        unknowns: 3,
        facts: vec![
            form(-1, &[(0, 1), (1, -3)]),
            form(1, &[(0, -1), (1, 3)]),
            form(-2, &[(0, 1), (2, -3)]),
            form(2, &[(0, -1), (2, 3)]),
        ],
        ..Problem::default()
    });
    // x = 2y, x = 4z + 2 and x >= 1: x = 2 holds, with y = 1 and z = 0.
    holds(&Problem {
        unknowns: 3,
        facts: vec![
            form(0, &[(0, 1), (1, -2)]),
            form(0, &[(0, -1), (1, 2)]),
            form(-2, &[(0, 1), (2, -4)]),
            form(2, &[(0, -1), (2, 4)]),
            form(-1, &[(0, 1)]),
        ],
        ..Problem::default()
    });
}

#[test]
fn an_unbounded_strip_with_no_whole_point_is_refuted() {
    // Unbounded along (1, 1, 1), with no equation and each fact divided
    // by its gcd already: branch and bound on the unknowns never ends.
    let problem = Problem {
        unknowns: 3,
        facts: vec![
            form(-1, &[(0, -3), (1, 2), (2, 1)]),
            form(0, &[(1, 1), (2, -1)]),
            form(1, &[(0, 2), (1, -3), (2, 1)]),
        ],
        ..Problem::default()
    };
    refuted(&problem);
}

#[test]
fn an_unbounded_problem_with_a_whole_point_gives_one() {
    // `3x - 3y + 2z >= 1` and `x - y <= 0`: unbounded every way the
    // first leaves open, and fractional where the simplex stops.
    let problem = Problem {
        unknowns: 3,
        facts: vec![
            form(-1, &[(0, 3), (1, -3), (2, 2)]),
            form(0, &[(0, -1), (1, 1)]),
            form(-1, &[(0, 2), (1, 2), (2, -3)]),
        ],
        ..Problem::default()
    };
    holds(&problem);
}

#[test]
fn a_slab_between_two_parallel_facts_with_no_whole_point_is_refuted() {
    // `1 <= 2x - 2y + 4z <= 1` over three unbounded unknowns.
    let problem = Problem {
        unknowns: 3,
        facts: vec![
            form(-1, &[(0, 2), (1, -2), (2, 4)]),
            form(1, &[(0, -2), (1, 2), (2, -4)]),
        ],
        ..Problem::default()
    };
    refuted(&problem);
}

#[test]
fn a_product_of_two_numbers_above_zero_is_above_zero() {
    // `p` stands for `x * y`: with `x >= 1` and `y >= 1`, `p <= 0` is
    // refuted only by the product of the two bounds.
    let problem = Problem {
        unknowns: 3,
        facts: vec![
            form(-1, &[(0, 1)]),
            form(-1, &[(1, 1)]),
            form(0, &[(2, -1)]),
        ],
        products: vec![(2, vec![0, 1])],
        ..Problem::default()
    };
    refuted(&problem);
}

#[test]
fn a_square_of_a_number_at_most_one_is_at_most_one() {
    // `p` stands for `x * x`: with `x <= 1`, `p >= 2` is refuted by the
    // fact `1 - x >= 0` times the factor `x`, which gives `x - p >= 0`.
    let problem = Problem {
        unknowns: 2,
        facts: vec![form(-2, &[(1, 1)]), form(1, &[(0, -1)])],
        products: vec![(1, vec![0, 0])],
        ..Problem::default()
    };
    refuted(&problem);
}

#[test]
fn a_rational_strictly_above_and_not_above_zero_is_refuted() {
    // `x > 0` and `-x >= 0`, of the rational sort.
    let problem = Problem {
        unknowns: 1,
        facts: vec![form(0, &[(0, 1)]), form(0, &[(0, -1)])],
        rational: vec![true],
        strict: vec![true, false],
        ..Problem::default()
    };
    refuted(&problem);
}

#[test]
fn a_product_of_strict_rational_facts_is_strict() {
    // `p > 0`, `1 - q > 0` and `pq - p >= 0`, `pq` the product of `p` and
    // `q`, of the rational sort: `p · (1 - q) > 0` is `p - pq > 0`.
    let problem = Problem {
        unknowns: 3,
        facts: vec![
            form(0, &[(0, 1)]),
            form(1, &[(1, -1)]),
            form(0, &[(0, -1), (2, 1)]),
        ],
        products: vec![(2, vec![0, 1])],
        rational: vec![true, true, true],
        strict: vec![true, true, false],
        ..Problem::default()
    };
    refuted(&problem);
}

#[test]
fn a_rational_between_zero_and_one_has_a_value() {
    // `3x - 1 > 0` and `1 - 2x > 0`: `x` between a third and a half, no
    // whole number, and a rational.
    let problem = Problem {
        unknowns: 1,
        facts: vec![form(-1, &[(0, 3)]), form(1, &[(0, -2)])],
        rational: vec![true],
        strict: vec![true, true],
        ..Problem::default()
    };
    holds(&problem);
}

#[test]
fn a_rational_below_zero_meets_its_facts() {
    // `x + 2 >= 0` and `-x - 1 > 0`: the rational sort has no `x >= 0`.
    let problem = Problem {
        unknowns: 1,
        facts: vec![form(2, &[(0, 1)]), form(-1, &[(0, -1)])],
        rational: vec![true],
        strict: vec![false, true],
        ..Problem::default()
    };
    holds(&problem);
}

#[test]
fn the_two_sorts_are_refuted_apart() {
    // A whole `n` between two halves, and a rational `x` that is fine.
    let problem = Problem {
        unknowns: 2,
        facts: vec![form(-1, &[(0, 2)]), form(1, &[(0, -2)]), form(0, &[(1, 1)])],
        rational: vec![false, true],
        strict: vec![false, false, true],
        ..Problem::default()
    };
    refuted(&problem);
}

#[test]
fn a_difference_of_rationals_splits_strictly() {
    // `x - 1/2 != 0` read as `2x - 1`, with `2x - 1 >= 0` and
    // `1 - 2x >= 0`: refuted, as `x` is a half.
    let problem = Problem {
        unknowns: 1,
        facts: vec![form(-1, &[(0, 2)]), form(1, &[(0, -2)])],
        differences: vec![form(-1, &[(0, 2)])],
        rational: vec![true],
        ..Problem::default()
    };
    refuted(&problem);
}

/// `2^bits`.
fn power_of_two(bits: u32) -> Integer {
    (0..bits).fold(Integer::ONE, |power, _| power.times(&Integer::from(2)))
}

/// The operations a refutation made, with its certificate checked.
fn refuted_in_operations(problem: &Problem) -> u64 {
    let mut left = BUDGET;
    match decide(problem, &mut left) {
        Answer::Refuted(certificate) => {
            let refuted = refutes(problem, &certificate);
            assert!(refuted.is_ok(), "{refuted:?}\n{problem:?}\n{certificate:?}");
        }
        other @ (Answer::Holds(_) | Answer::Stopped) => {
            panic!("expected a refutation of {problem:?}, found {other:?}")
        }
    }
    BUDGET - left
}

/// An aligned address `n = 8q` whose successor is `n + 1 = 8q' + r'`,
/// `r' <= 7`, `r' != 1`, with `n < bound`. Unknowns: `n`, `q`, `q'`,
/// `r'`.
fn successor_of_aligned(bound: &Integer) -> Problem {
    Problem {
        unknowns: 4,
        facts: vec![
            form(0, &[(0, 1), (1, -8)]),
            form(0, &[(0, -1), (1, 8)]),
            form(1, &[(0, 1), (2, -8), (3, -1)]),
            form(-1, &[(0, -1), (2, 8), (3, 1)]),
            form(7, &[(3, -1)]),
            Form::of(bound.minus(&Integer::ONE), vec![(0, Integer::from(-1))]),
        ],
        differences: vec![form(-1, &[(3, 1)])],
        ..Problem::default()
    }
}

#[test]
fn a_remainder_of_an_aligned_number_is_refuted_whatever_its_bound() {
    // On the branch `r' >= 2`, `r' = 8(q - q') + 1` has no whole value in
    // `[2, 7]`: the bound `r' >= 2` is `q - q' >= 1` on the whole points of
    // the equations, and `r' <= 7` is `q - q' <= 0`. Branch and bound on
    // `n` or `q` splits one value at a time over the bound, so the count
    // is the same at 2^64 and at 2^128, and small.
    let at_64 = refuted_in_operations(&successor_of_aligned(&power_of_two(64)));
    let at_128 = refuted_in_operations(&successor_of_aligned(&power_of_two(128)));
    let unbounded = refuted_in_operations(&Problem {
        facts: successor_of_aligned(&Integer::ONE).facts[..5].to_vec(),
        ..successor_of_aligned(&Integer::ONE)
    });
    println!("operations: {at_64} at 2^64, {at_128} at 2^128, {unbounded} with no bound");
    assert!(at_64 <= 2_000, "{at_64} operations at 2^64");
    assert!(at_128 <= 2_000, "{at_128} operations at 2^128");
}

/// The first search of `mutex.lock` (`library/mutex.lus`), made smaller
/// while branch and bound alone still walks it, over words of `bits`:
/// `w = 2^bits`. Unknowns: `low = n - w·high` (0, 1, 2), `t` (3), `v`
/// and its quotient `p` (4, 5), `next >= n + 1` (6), `d =
/// truncated_difference(next, v)` (7), `m` (8), `s` and its quotient
/// `c` (9, 10), with `t >= w·v - w²·p + d`, `s >= w·c`, `c >= m`,
/// `s >= t`, `s < w²`, `v >= w·p`, `low = m`, and `low = m` giving `n =
/// v`. The goal is `n = v`.
fn ticket_words(bits: u32) -> Problem {
    let w = power_of_two(bits);
    let square = w.times(&w);
    let of = |constant: Integer, terms: &[(u32, Integer)]| Form::of(constant, terms.to_vec());
    let one = Integer::ONE;
    let minus = Integer::from(-1);
    Problem {
        unknowns: 11,
        facts: vec![
            of(
                Integer::ZERO,
                &[(0, minus.clone()), (1, one.clone()), (2, w.negated())],
            ),
            of(
                Integer::ZERO,
                &[(0, one.clone()), (1, minus.clone()), (2, w.clone())],
            ),
            of(Integer::ZERO, &[(4, one.clone()), (5, w.negated())]),
            of(
                Integer::ZERO,
                &[
                    (3, one.clone()),
                    (4, w.negated()),
                    (5, square.clone()),
                    (7, minus.clone()),
                ],
            ),
            of(Integer::ZERO, &[(9, one.clone()), (10, w.negated())]),
            of(Integer::ZERO, &[(8, minus.clone()), (10, one.clone())]),
            of(minus.clone(), &[(1, minus.clone()), (6, one.clone())]),
            of(square.minus(&one), &[(9, minus.clone())]),
            of(Integer::ZERO, &[(3, minus.clone()), (9, one.clone())]),
            of(Integer::ZERO, &[(0, one.clone()), (8, minus.clone())]),
            of(Integer::ZERO, &[(0, minus.clone()), (8, one.clone())]),
        ],
        differences: vec![form(0, &[(1, -1), (4, 1)])],
        guarded: vec![
            Guarded {
                guards: vec![form(0, &[(4, -1), (6, 1)])],
                terms: vec![
                    form(0, &[(4, 1), (6, -1), (7, 1)]),
                    form(0, &[(4, -1), (6, 1), (7, -1)]),
                ],
            },
            Guarded {
                guards: vec![
                    of(
                        Integer::ZERO,
                        &[(1, one.clone()), (2, w.negated()), (8, minus.clone())],
                    ),
                    of(
                        Integer::ZERO,
                        &[(1, minus.clone()), (2, w.clone()), (8, one.clone())],
                    ),
                ],
                terms: vec![form(0, &[(1, 1), (4, -1)]), form(0, &[(1, -1), (4, 1)])],
            },
        ],
        ..Problem::default()
    }
}

#[test]
fn the_words_of_a_ticket_are_cut_and_not_walked() {
    // Branch and bound splits on `next`, one value of its 2^bits at a
    // time; the defining bounds of the values found cut the range at
    // once (`cuts.rs`): some thousands of operations at each width,
    // where the walk passes a hundred million at 2^8.
    for bits in [16, 32, 64] {
        let operations = refuted_in_operations(&ticket_words(bits));
        assert!(operations <= 20_000, "{operations} operations at 2^{bits}");
    }
}
