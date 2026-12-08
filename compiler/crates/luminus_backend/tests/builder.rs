//! The builder of a body: one block open at a time, a block reserved
//! under the block open where its construct begins, every reserved block
//! written, and a tail call found where a return gives back a call's
//! results.

use luminus_backend::code::{
    Comparison, Convention, Cycle, Declared, End, FunctionBuilder, FunctionFacts, MachineType,
    Operation, Program, ScalarFacts, Unwritten, Width,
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
    })
}

#[test]
fn a_branch_and_its_join_are_written_in_order_with_their_dominators() {
    let mut program = Program::new();
    let function = declare(&mut program, "least", Convention::Internal);
    let (mut builder, entry) = FunctionBuilder::new(&program, function).expect("declared");
    let mut writer = builder.open(entry);
    let [a, b] = [0, 1].map(|place| writer.parameters().get(place).expect("two parameters"));
    let join = writer.reserve(&[WORD]);
    let left = writer.reserve(&[]);
    let right = writer.reserve(&[]);
    let below = writer.compare(Comparison::Less { signed: false }, a, b);
    let (join_block, left_block, right_block) = (join.block(), left.block(), right.block());
    writer.branch(below, (left_block, &[]), (right_block, &[]));
    builder.open(left).jump(join_block, &[a]);
    builder.open(right).jump(join_block, &[b]);
    let writer = builder.open(join);
    let least = writer.parameters().get(0).expect("one parameter");
    writer.give(&[least]);
    let body = builder.finish().expect("every block written");

    assert_eq!(body.block_count(), 4);
    let entry = body.block(body.entry());
    assert_eq!(entry.dominator(), None);
    assert_eq!(entry.parameters().len(), 2);
    assert_eq!(entry.instructions().count(), 1);
    for block in [join_block, left_block, right_block] {
        assert_eq!(body.block(block).dominator(), Some(body.entry()));
    }
    assert!(matches!(body.block(join_block).end(), End::Return(_)));
    assert_eq!(
        body.successors(entry.end()).collect::<Vec<_>>(),
        vec![left_block, right_block]
    );
}

#[test]
fn a_block_reserved_and_never_written_is_refused() {
    let mut program = Program::new();
    let function = declare(&mut program, "lost", Convention::Internal);
    let (mut builder, entry) = FunctionBuilder::new(&program, function).expect("declared");
    let mut writer = builder.open(entry);
    let lost = writer.reserve(&[]);
    let lost_block = lost.block();
    drop(lost);
    writer.unreachable();
    assert_eq!(builder.finish().err(), Some(Unwritten(lost_block)));
}

#[test]
fn a_call_of_its_cycle_given_back_is_a_tail_call() {
    let mut program = Program::new();
    let cycle = Convention::Cycle(Cycle(0));
    let even = declare(&mut program, "even", cycle);
    let odd = declare(&mut program, "odd", cycle);
    let outside = declare(&mut program, "outside", Convention::Internal);

    let (mut builder, entry) = FunctionBuilder::new(&program, even).expect("declared");
    let mut writer = builder.open(entry);
    let arguments: Vec<_> = writer.parameters().iter().collect();
    let results = writer.call(odd, &arguments);
    let given: Vec<_> = results.iter().collect();
    writer.give(&given);
    let body = builder.finish().expect("written");
    let entry = body.block(body.entry());
    assert_eq!(entry.instructions().count(), 0);
    assert!(matches!(entry.end(), End::TailCall { function, .. } if function == odd));
    assert_eq!(body.value_count(), 2);

    // A call of a function of no cycle stays a call.
    let (mut builder, entry) = FunctionBuilder::new(&program, even).expect("declared");
    let mut writer = builder.open(entry);
    let arguments: Vec<_> = writer.parameters().iter().collect();
    let results = writer.call(outside, &arguments);
    let given: Vec<_> = results.iter().collect();
    writer.give(&given);
    let body = builder.finish().expect("written");
    let entry = body.block(body.entry());
    let call = entry.instructions().next().expect("the call");
    assert!(matches!(
        body.instruction(call).operation(),
        Operation::Call { .. }
    ));
    assert!(matches!(entry.end(), End::Return(_)));
}
