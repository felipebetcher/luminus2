//! The verifier and the printer: a function written right is defined, a
//! function wrong in the way each check reads is refused with that
//! check's name, and a program and a function refused are printed.

use luminus_backend::code::{
    Check, Comparison, Convention, Cycle, Declared, Function, FunctionBuilder, FunctionFacts,
    MachineType, Precision, Program, Range, ScalarFacts, Width, define, text_of_function,
    text_of_program,
};
use luminus_copies::{CType, Prototype};
use luminus_structures::Id;

const WORD: MachineType = MachineType::Integer(Width::Bits64);

fn declare(program: &mut Program, convention: Convention, facts: ScalarFacts) -> Id<Function> {
    program.declare(Declared {
        name: "f".to_owned(),
        parameters: vec![(WORD, facts); 2],
        results: vec![WORD],
        convention,
        facts: FunctionFacts::default(),
        c_type: None,
    })
}

/// The function whose entry branches on `a < b` to two sides, each
/// jumping to a join with one of the two, which the join gives back.
#[test]
fn a_function_written_right_is_defined() {
    let mut program = Program::new();
    let function = declare(&mut program, Convention::Internal, ScalarFacts::default());
    let (mut builder, entry) = FunctionBuilder::new(&mut program, function).expect("declared");
    let mut writer = builder.open(entry);
    let [a, b] = [0, 1].map(|place| writer.parameters().get(place).expect("two parameters"));
    let join = writer.reserve(&[WORD]);
    let left = writer.reserve(&[]);
    let right = writer.reserve(&[]);
    let below = writer.compare(Comparison::Less { signed: true }, a, b);
    let join_block = join.block();
    writer.branch(below, (left.block(), &[]), (right.block(), &[]));
    builder.open(left).jump(join_block, &[a]);
    builder.open(right).jump(join_block, &[b]);
    let writer = builder.open(join);
    let result = writer.parameters().get(0).expect("one parameter");
    writer.give(&[result]);
    let body = builder.finish().expect("every block written");
    assert_eq!(define(&mut program, function, body), Ok(()));
}

#[test]
fn a_jump_from_outside_the_claimed_subtree_is_refused_by_dominators() {
    let mut program = Program::new();
    let function = declare(&mut program, Convention::Internal, ScalarFacts::default());
    let (mut builder, entry) = FunctionBuilder::new(&mut program, function).expect("declared");
    let mut writer = builder.open(entry);
    let a = writer.parameters().get(0).expect("a parameter");
    let left = writer.reserve(&[]);
    let right = writer.reserve(&[]);
    let equal = writer.compare(Comparison::Equal, a, a);
    writer.branch(equal, (left.block(), &[]), (right.block(), &[]));
    let mut writer = builder.open(left);
    let inner = writer.reserve(&[]);
    let inner_block = inner.block();
    writer.jump(inner_block, &[]);
    // The right side jumps into a block the left side claims.
    builder.open(right).jump(inner_block, &[]);
    builder.open(inner).give(&[a]);
    let body = builder.finish().expect("every block written");
    let refusal = define(&mut program, function, body).expect_err("refused");
    assert_eq!(refusal.check, Check::Dominators);
}

#[test]
fn a_block_no_edge_reaches_is_refused_by_reached() {
    let mut program = Program::new();
    let function = declare(&mut program, Convention::Internal, ScalarFacts::default());
    let (mut builder, entry) = FunctionBuilder::new(&mut program, function).expect("declared");
    let mut writer = builder.open(entry);
    let a = writer.parameters().get(0).expect("a parameter");
    let alone = writer.reserve(&[]);
    writer.give(&[a]);
    builder.open(alone).unreachable();
    let body = builder.finish().expect("every block written");
    let refusal = define(&mut program, function, body).expect_err("refused");
    assert_eq!(refusal.check, Check::Reached);
}

#[test]
fn a_value_of_one_side_used_on_the_other_is_refused_by_uses() {
    let mut program = Program::new();
    let function = declare(&mut program, Convention::Internal, ScalarFacts::default());
    let (mut builder, entry) = FunctionBuilder::new(&mut program, function).expect("declared");
    let mut writer = builder.open(entry);
    let a = writer.parameters().get(0).expect("a parameter");
    let join = writer.reserve(&[WORD]);
    let left = writer.reserve(&[]);
    let right = writer.reserve(&[]);
    let equal = writer.compare(Comparison::Equal, a, a);
    let join_block = join.block();
    writer.branch(equal, (left.block(), &[]), (right.block(), &[]));
    let mut writer = builder.open(left);
    let seven = writer.constant(WORD, 7);
    writer.jump(join_block, &[seven]);
    builder.open(right).jump(join_block, &[seven]);
    let writer = builder.open(join);
    let result = writer.parameters().get(0).expect("one parameter");
    writer.give(&[result]);
    let body = builder.finish().expect("every block written");
    let refusal = define(&mut program, function, body).expect_err("refused");
    assert_eq!(refusal.check, Check::Uses);
}

#[test]
fn a_comparison_of_two_widths_is_refused_by_types() {
    let mut program = Program::new();
    let function = declare(&mut program, Convention::Internal, ScalarFacts::default());
    let (mut builder, entry) = FunctionBuilder::new(&mut program, function).expect("declared");
    let mut writer = builder.open(entry);
    let a = writer.parameters().get(0).expect("a parameter");
    let narrow = writer.constant(MachineType::Integer(Width::Bits32), 1);
    let _ = writer.compare(Comparison::Equal, a, narrow);
    writer.give(&[a]);
    let body = builder.finish().expect("every block written");
    let refusal = define(&mut program, function, body).expect_err("refused");
    assert_eq!(refusal.check, Check::Types);
}

#[test]
fn a_tail_call_out_of_a_cycle_is_refused_by_tail_calls() {
    let mut program = Program::new();
    let function = declare(&mut program, Convention::Internal, ScalarFacts::default());
    let (mut builder, entry) = FunctionBuilder::new(&mut program, function).expect("declared");
    let writer = builder.open(entry);
    let [a, b] = [0, 1].map(|place| writer.parameters().get(place).expect("two parameters"));
    writer.tail_call(function, &[a, b]);
    let body = builder.finish().expect("every block written");
    let refusal = define(&mut program, function, body).expect_err("refused");
    assert_eq!(refusal.check, Check::TailCalls);
}

#[test]
fn a_range_past_the_width_is_refused_by_facts() {
    let mut program = Program::new();
    let past = ScalarFacts {
        defined: true,
        range: Some(Range { low: 0, high: 300 }),
    };
    let function = program.declare(Declared {
        name: "f".to_owned(),
        parameters: vec![(MachineType::Integer(Width::Bits8), past)],
        results: vec![],
        convention: Convention::Internal,
        facts: FunctionFacts::default(),
        c_type: None,
    });
    let (mut builder, entry) = FunctionBuilder::new(&mut program, function).expect("declared");
    builder.open(entry).give(&[]);
    let body = builder.finish().expect("every block written");
    let refusal = define(&mut program, function, body).expect_err("refused");
    assert_eq!(refusal.check, Check::Facts);
}

#[test]
fn data_not_of_the_program_is_refused_by_exists() {
    let mut program = Program::new();
    let function = declare(&mut program, Convention::Internal, ScalarFacts::default());
    let (mut builder, entry) = FunctionBuilder::new(&mut program, function).expect("declared");
    let mut writer = builder.open(entry);
    let a = writer.parameters().get(0).expect("a parameter");
    let _ = writer.data_address(Id::from_index(3));
    writer.give(&[a]);
    let body = builder.finish().expect("every block written");
    let refusal = define(&mut program, function, body).expect_err("refused");
    assert_eq!(refusal.check, Check::Exists);
}

#[test]
fn a_refused_function_is_printed_with_its_blocks() {
    let mut program = Program::new();
    let function = declare(
        &mut program,
        Convention::Cycle(Cycle(0)),
        ScalarFacts::default(),
    );
    let (mut builder, entry) = FunctionBuilder::new(&mut program, function).expect("declared");
    let mut writer = builder.open(entry);
    let a = writer.parameters().get(0).expect("a parameter");
    let alone = writer.reserve(&[]);
    writer.give(&[a]);
    builder.open(alone).unreachable();
    let body = builder.finish().expect("every block written");
    let printed = text_of_function(&program, function, Some(&body));
    assert_eq!(
        printed,
        "function f(i64, i64) -> (i64) cycle 0 {\n\
         b0(v0: i64, v1: i64):\n  return v0\n\
         b1() under b0:\n  unreachable\n}\n"
    );
    assert!(define(&mut program, function, body).is_err());
}

#[test]
fn a_program_is_printed_with_its_symbols_data_and_functions() {
    let mut program = Program::new();
    let int = MachineType::Integer(Width::Bits32);
    let puts = program.symbol(b"puts", puts_prototype());
    let greeting = program.data(b"hi\0", 1);
    let main = program.declare(Declared {
        name: "main".to_owned(),
        parameters: vec![],
        results: vec![int],
        convention: Convention::Symbol,
        facts: FunctionFacts::default(),
        c_type: None,
    });
    let (mut builder, entry) = FunctionBuilder::new(&mut program, main).expect("declared");
    let mut writer = builder.open(entry);
    let address = writer.data_address(greeting);
    let _ = writer.call_symbol(puts, &[address]);
    let zero = writer.constant(int, 0);
    writer.give(&[zero]);
    let body = builder.finish().expect("every block written");
    assert_eq!(define(&mut program, main, body), Ok(()));
    assert_eq!(
        text_of_program(&program),
        "symbol puts(address) -> (i32)\n\
         data d0 = \"hi\\x00\", align 1\n\
         \n\
         function main() -> (i32) symbol {\n\
         b0():\n  v0 = address of d0\n  v1 = call symbol puts(v0)\n  v2 = constant i32 0\n  return v2\n}\n"
    );
}

/// C's `int puts(const char *)`.
fn puts_prototype() -> Prototype {
    Prototype::new(
        vec![CType::Address],
        None,
        Some(CType::Number {
            bytes: 4,
            signed: true,
        }),
    )
}

/// A call of a C symbol a variant crosses to waits on the lowering's
/// slots of a variant: the symbol has no signature, and the call is
/// refused.
#[test]
fn a_call_of_a_symbol_a_variant_crosses_to_is_refused() {
    let mut program = Program::new();
    let option = CType::Variant {
        records: vec![CType::Record(vec![CType::Address]), CType::Record(vec![])],
        size: 8,
        align: 8,
        tag: 0,
    };
    let takes = program.symbol(b"takes", Prototype::new(vec![option], None, None));
    let main = program.declare(Declared {
        name: "main".to_owned(),
        parameters: vec![],
        results: vec![],
        convention: Convention::Symbol,
        facts: FunctionFacts::default(),
        c_type: None,
    });
    let (mut builder, entry) = FunctionBuilder::new(&mut program, main).expect("declared");
    let mut writer = builder.open(entry);
    let _ = writer.call_symbol(takes, &[]);
    writer.give(&[]);
    let body = builder.finish().expect("every block written");
    let refused = define(&mut program, main, body).expect_err("the call waits");
    assert_eq!(refused.check, Check::Types);
}

/// A float is a value of the code form: a function takes one and passes
/// it to C's `sqrtf`, which gives one back.
#[test]
fn a_float_crosses_to_c_as_itself() {
    let mut program = Program::new();
    let single = MachineType::Float(Precision::Single);
    let float = CType::Float { bytes: 4 };
    let sqrtf = program.symbol(
        b"sqrtf",
        Prototype::new(vec![float.clone()], None, Some(float)),
    );
    let root = program.declare(Declared {
        name: "root".to_owned(),
        parameters: vec![(single, ScalarFacts::default())],
        results: vec![single],
        convention: Convention::Symbol,
        facts: FunctionFacts::default(),
        c_type: None,
    });
    let (mut builder, entry) = FunctionBuilder::new(&mut program, root).expect("declared");
    let mut writer = builder.open(entry);
    let x = writer.parameters().get(0).expect("a parameter");
    let root_of_x = writer.call_symbol(sqrtf, &[x]).get(0).expect("a result");
    writer.give(&[root_of_x]);
    let body = builder.finish().expect("every block written");
    assert_eq!(define(&mut program, root, body), Ok(()));
    assert_eq!(
        text_of_program(&program),
        "symbol sqrtf(f32) -> (f32)\n\
         \n\
         function root(f32) -> (f32) symbol {\n\
         b0(v0: f32):\n  v1 = call symbol sqrtf(v0)\n  return v1\n}\n"
    );
}
