//! The builder of a body: one block open at a time, a block reserved
//! under the block open where its construct begins, every reserved block
//! written, and a tail call found where a return gives back a call's
//! results.

use luminus_backend::code::{
    Comparison, Convention, Cycle, Declared, FunctionBuilder, FunctionFacts, MachineType, Program,
    ScalarFacts, Unfinished, Width, text_of_function,
};

const WORD: MachineType = MachineType::Integer(Width::Bits64);

fn declare(
    program: &mut Program,
    name: &str,
    convention: Convention,
) -> luminus_structures::Id<luminus_backend::code::Function> {
    program.declare(Declared {
        name: name.to_owned(),
        parameters: vec![(WORD, ScalarFacts::default()); 2],
        results: vec![WORD],
        convention,
        facts: FunctionFacts::default(),
        c_type: None,
    })
}

#[test]
fn a_branch_and_its_join_are_written_with_their_dominators() {
    let mut program = Program::new();
    let function = declare(&mut program, "least", Convention::Internal);
    let (mut builder, entry) = FunctionBuilder::new(&mut program, function).expect("declared");
    let mut writer = builder.open(entry);
    let [a, b] = [0, 1].map(|place| writer.parameters().get(place).expect("two parameters"));
    let join = writer.reserve(&[WORD]);
    let left = writer.reserve(&[]);
    let right = writer.reserve(&[]);
    let below = writer.compare(Comparison::Less { signed: false }, a, b);
    let join_block = join.block();
    writer.branch(below, (left.block(), &[]), (right.block(), &[]));
    builder.open(left).jump(join_block, &[a]);
    builder.open(right).jump(join_block, &[b]);
    let writer = builder.open(join);
    let least = writer.parameters().get(0).expect("one parameter");
    writer.give(&[least]);
    let body = builder.finish().expect("every block written");
    assert_eq!(
        text_of_function(&program, function, Some(&body)),
        "function least(i64, i64) -> (i64) {\n\
         b0(v0: i64, v1: i64):\n  v3 = less unsigned v0, v1\n  branch v3, b2(), b3()\n\
         b1(v2: i64) under b0:\n  return v2\n\
         b2() under b0:\n  jump b1(v0)\n\
         b3() under b0:\n  jump b1(v1)\n}\n"
    );
}

#[test]
fn a_block_reserved_and_never_written_is_refused() {
    let mut program = Program::new();
    let function = declare(&mut program, "lost", Convention::Internal);
    let (mut builder, entry) = FunctionBuilder::new(&mut program, function).expect("declared");
    let mut writer = builder.open(entry);
    let lost = writer.reserve(&[]);
    let lost_block = lost.block();
    drop(lost);
    writer.unreachable();
    assert_eq!(
        builder.finish().err(),
        Some(Unfinished::Unwritten(lost_block))
    );
}

#[test]
fn a_call_of_its_cycle_given_back_is_a_tail_call() {
    let mut program = Program::new();
    let cycle = Convention::Cycle(Cycle(0));
    let even = declare(&mut program, "even", cycle);
    let odd = declare(&mut program, "odd", cycle);
    let outside = declare(&mut program, "outside", Convention::Internal);
    for (callee, end) in [
        (odd, "  tail call odd(v0, v1)\n"),
        (outside, "  v2 = call outside(v0, v1)\n  return v2\n"),
    ] {
        let (mut builder, entry) = FunctionBuilder::new(&mut program, even).expect("declared");
        let mut writer = builder.open(entry);
        let arguments: Vec<_> = writer.parameters().iter().collect();
        let results = writer.call(callee, &arguments);
        let given: Vec<_> = results.iter().collect();
        writer.give(&given);
        let body = builder.finish().expect("written");
        assert_eq!(
            text_of_function(&program, even, Some(&body)),
            format!(
                "function even(i64, i64) -> (i64) cycle 0 {{\nb0(v0: i64, v1: i64):\n{end}}}\n"
            )
        );
    }
}
