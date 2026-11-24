//! The search over problems written by hand as the kernel reads them:
//! `a <= b` is `b - a >= 0`, `a < b` is `b - a - 1 >= 0`, an equality two
//! facts, and `truncated_difference` an unknown with two guarded facts.
//! Every answer is read back: a certificate through the kernel's check,
//! and a counterexample through `Problem::holds`.

use luminus_checker::certificate::refutes;
use luminus_decide::{Answer, decide};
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
        other => panic!("expected a refutation of {problem:?}, found {other:?}"),
    }
}

fn holds(problem: &Problem) {
    match decide(problem, &mut budget()) {
        Answer::Holds(values) => assert!(problem.holds(&values), "{problem:?} {values:?}"),
        other => panic!("expected a solution of {problem:?}, found {other:?}"),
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
