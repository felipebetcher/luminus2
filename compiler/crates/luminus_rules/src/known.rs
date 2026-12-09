//! The names the rules know (`language/theory.md`, Conversion and
//! equality): `Unit`, `Empty`, `Equal`, `Equivalent`, `Quotient`,
//! the formers of the judgments read off a type (`Known::Judged`), and
//! `Computes`, which is a definition, as `NoSize` and `Plain` are. A declared former the judgments read otherwise than by
//! its class is stated with how (`Known::Former`): its declaration is
//! the trust boundary, and the statement is checked for shape alone.
//!
//! A block states which of its members are these (`luminus_terms`,
//! `Known`). Nothing is taken on trust: `stated_known` checks that the
//! member has the shape its rule reads, so the rule is sound for any
//! member stated, whatever its name and wherever it is declared. A rule
//! that produces another of them, as a row of `Equal` gives `Empty`,
//! reaches it through what the member states, so no table of the run
//! holds them.
//!
//! Time: O(the binders and the constructors of the member) to check a
//! shape, once for each block; O(1) to ask what a member is.

use crate::enumerations::{
    BoundForm, IntegerForm, InvariantKind, ListForm, NaturalForm, OptionForm,
};
use luminus_rules_block_in_work::layer::HoldsWork;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::CheckedForRules;
use luminus_rules_conversion::rules_only::KindsForRules;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_rules_conversion::rules_only::StatedLawsForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_conversion::rules_only::TypeOfWaitingForRules;
use luminus_rules_typing::layer::HoldsTyping;
use luminus_rules_typing::rules_only::ShapeForRules;
use std::sync::Arc;

use luminus_terms::{
    Class, Declaration, Instruction, Judgment, Known, ListFunction, Member, Memory, NumberOf,
    Operation, Read, Stating, Table, Target, Term,
};

use crate::admission::check::Check;
use luminus_rules_layout::{LayoutField, LayoutNode, ScalarKind};

/// The mention a block states it read beside its terms, by the role a
/// rule asks for and the member that role names (`Known::stating`), the
/// lemma of a rule naming itself: the mention, and the member it
/// mentions.
pub(crate) type StatedReads = luminus_structures::Map<
    (
        Stating,
        Option<luminus_rules_block_in_work::rules_in_force::Symbol>,
    ),
    (Term, luminus_rules_block_in_work::rules_in_force::Symbol),
>;
use crate::value::{Arguments, Global, RigidNode, Value};
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::layer::Aside;

impl<'s> Check<'s> {
    /// Whether a type is the `Unit` the rules know: what a function with
    /// no `->` gives, and the type of a block with no value where
    /// nothing is expected of it (`language/syntax.md`, Functions,
    /// Blocks). O(1) past the head of the type.
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, and the bound of the check.
    pub fn is_the_unit(&mut self, type_: Value) -> Result<bool, Refusal> {
        Ok(match self.converting().settled_head(type_)?.rigid() {
            Some(rigid) => {
                let node = self.machine.region()[rigid];
                self.converting().known_name(node.global()) == Some(Known::Unit)
            }
            None => false,
        })
    }

    /// Whether a member is an instance of `judgment` at `former`
    /// (`Known::Instance`): its type is
    /// `function (x1: A1, ..., xn: An, p1: J1(X1), ...) -> J(F(x1, ..., xn))`,
    /// the binders of the former in order, each of the type the former
    /// states and given to it as itself, then premises, each a judgment at a type or a proposition, a fact
    /// whoever runs the walk holds. So the walk applies it to
    /// the arguments of the former as they stand, with no unification and
    /// no search (`judgment.rs`, `instance_premises`). An instance at
    /// chosen arguments would beside the reading by the former be
    /// incoherent, as Rust found of an `impl Send` at chosen arguments
    /// (`suspicious_auto_trait_impls`, rust-lang/rust#93367): what depends
    /// on an argument is a premise, which the model's lemma states and the
    /// walk asks.
    ///
    /// The instance of `Splits` is the former's instance of `Fractional`
    /// (`language/proofs.md`, `Splits`): its binders are the former's but
    /// its part, the first of the known `Part`, and it gives
    /// `Fractional(function (part) { F(x1, ..., part, ..., xn) })`, the
    /// former abstracted at its part, as Iris's `Fractional Φ` is of a
    /// predicate with its other arguments fixed (`bi/lib/fractional.v`).
    /// O(the binders).
    // tidy(decides judgment_one_value): a match that names every judgment: which an instance leaves
    // a part out of
    fn is_instance(&mut self, global: Global, judgment: Judgment, former: Global) -> Rule<bool> {
        let declared = self.machine.type_by_rule(&self.writer, former)?;
        let arity = match self.converting().settled_head(declared)?.function_type() {
            Some(_) => self.converting().telescope(declared)?.count(),
            None => 0,
        };
        let part = match judgment {
            Judgment::Splits => match self.converting().part_binder(declared)? {
                Some((position, of)) => Some((position, of)),
                None => return Ok(false),
            },
            Judgment::Objective
            | Judgment::Capturable
            | Judgment::NoSize
            | Judgment::Plain
            | Judgment::NoMask
            | Judgment::OneValue
            | Judgment::Depth => None,
        };
        // The instance's own binders: the former's, but its part.
        let own = arity - u32::from(part.is_some());
        let mut type_ = self.machine.type_by_rule(&self.writer, global)?;
        // The value each binder of the former is given: the instance's
        // binder, or at the part the variable the family is applied to.
        let mut given = Vec::with_capacity(arity as usize);
        // A judgment defined as a function type, as `Plain`, is the
        // result, and none of its binders is the instance's.
        if self.converting().judgment_goal(type_)?.is_none()
            && let Some(_) = self.converting().settled_head(type_)?.function_type()
        {
            let mut telescope = self.converting().telescope(type_)?;
            // The former's binders, given the instance's: each binder of
            // the instance is of the type of the former's, so it is applied
            // at every argument the former takes and at no narrower one.
            let mut binders = match arity {
                0 => None,
                _ => Some(self.converting().telescope(declared)?),
            };
            let mut taken = 0;
            while telescope.given() < telescope.count() {
                if let (Some((at, of)), Some(binders)) = (part, &mut binders)
                    && given.len() == at as usize
                {
                    let variable = self.typing().new_variable(of);
                    self.converting().give(binders, variable)?;
                    given.push(variable);
                    continue;
                }
                let ours = self.converting().parameter(&telescope)?;
                if taken >= own {
                    if self.converting().judgment_goal(ours)?.is_none()
                        && !self.converting().class_of(ours)?.proposition
                    {
                        return Ok(false);
                    }
                } else if let Some(binders) = &binders {
                    let theirs = self.converting().parameter(binders)?;
                    if !self.converting().converts_levels_aside(ours, theirs)? {
                        return Ok(false);
                    }
                }
                let local = self.converting().bind(&mut telescope)?;
                if taken < own {
                    given.push(local);
                    if let Some(binders) = &mut binders {
                        self.converting().give(binders, local)?;
                    }
                }
                taken += 1;
            }
            type_ = self.converting().result(&telescope)?;
        }
        // A part last among the binders comes after the instance's.
        if let Some((at, of)) = part
            && given.len() == at as usize
        {
            given.push(self.typing().new_variable(of));
        }
        if given.len() != arity as usize {
            return Ok(false);
        }
        let at_former = match part {
            Some((at, _)) => match self.fractional_family(type_)? {
                Some(family) => self
                    .converting()
                    .applied_to(family, &[given[at as usize].into()])?,
                None => return Ok(false),
            },
            None => {
                let Some((of, at_former)) = self.converting().judgment_goal(type_)? else {
                    return Ok(false);
                };
                if of != judgment {
                    return Ok(false);
                }
                at_former
            }
        };
        let Some(node) = self
            .converting()
            .settled_head(at_former)?
            .member_applied(self.machine.region())
        else {
            return Ok(false);
        };
        let head = node.global();
        let same_block = match (self.machine.block_of(head), self.machine.block_of(former)) {
            (Some(one), Some(other)) => Arc::ptr_eq(one, other),
            (None, None) => true,
            _ => false,
        };
        if !same_block || head.member() != former.member() {
            return Ok(false);
        }
        let arguments = node.given();
        if arguments.count() as usize != arity as usize {
            return Ok(false);
        }
        for (position, parameter) in given.into_iter().enumerate() {
            let argument = self.converting().argument_at(arguments, position as u32)?;
            let (Some(given), bound) =
                (self.converting().settled_head(argument)?.local(), parameter)
            else {
                return Ok(false);
            };
            if given != bound {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The family of a type `Fractional(family)`, where its head is stated
    /// `Known::Fractional`. O(1) past its weak head.
    fn fractional_family(&mut self, type_: Value) -> Rule<Option<Value>> {
        let Some(node) = self
            .converting()
            .settled_head(type_)?
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        if self.converting().known_name(node.global()) != Some(Known::Fractional) {
            return Ok(None);
        }
        let arguments = node.given();
        if arguments.count() != 1 {
            return Ok(None);
        }
        Ok(Some(self.converting().argument_at(arguments, 0)?))
    }

    /// Whether a member is `Fractional(Token)`: a `type` of one parameter,
    /// a family of tokens over one binder of the known `Part`. What its
    /// fields are, `split` and `join`, its role's type says where it is
    /// declared (`luminus_names`, `role_table.rs`). O(1).
    fn is_fractional(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 1)) = self.former_type(global)? else {
            return Ok(false);
        };
        let Some((types, _, _)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        let Some((binders, _, result)) = self.opened_binders(types[0], 1)? else {
            return Ok(false);
        };
        Ok(
            self.converting().known_head(binders[0])? == Some(Known::Part)
                && matches!(
                    self.converting().settled_head(result)?.sort_parts(),
                    Some((Some(Class::Tracked), _))
                ),
        )
    }

    /// Whether a member is `Divisible(Token)`: a `type` of one parameter,
    /// a family of tokens over a type, a `Pointer` of it and the known
    /// `Part`, which the cut through an instance reads (`luminus_rules_typing`,
    /// `cut_and_mend.rs`). O(1).
    fn is_divisible(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 1)) = self.former_type(global)? else {
            return Ok(false);
        };
        let Some((types, _, _)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        let Some((binders, _, result)) = self.opened_binders(types[0], 3)? else {
            return Ok(false);
        };
        Ok(self
            .converting()
            .settled_head(binders[0])?
            .sort_parts()
            .is_some()
            && matches!(
                self.converting().known_head(binders[1])?,
                Some(Known::Former {
                    memory: Some(luminus_terms::Memory::Pointer),
                    ..
                })
            )
            && self.converting().known_head(binders[2])? == Some(Known::Part)
            && matches!(
                self.converting().settled_head(result)?.sort_parts(),
                Some((Some(Class::Tracked), _))
            ))
    }

    /// Whether a member is `Shelled(Token)`: a `type` of one parameter,
    /// a family of tokens over a cell's type, an address, a content and a
    /// part (`is_family_type`). O(1).
    fn is_shelled(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 1)) = self.former_type(global)? else {
            return Ok(false);
        };
        let Some((types, _, _)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        self.is_family_type(types[0])
    }

    /// Whether a type is that of the family of a shell, `function (T:
    /// Type, at: Pointer(T), content: Content(T), part: Part) -> tracked
    /// Type`: the last binder of `Shell` and the parameter of `Shelled`.
    /// O(its binders).
    fn is_family_type(&mut self, type_: Value) -> Rule<bool> {
        let Some((binders, own, result)) = self.opened_binders(type_, 4)? else {
            return Ok(false);
        };
        let at = matches!(
            self.converting().known_applied(binders[1])?,
            Some((Known::Former { memory: Some(luminus_terms::Memory::Pointer), .. }, ref given))
                if given.len() == 1 && self.same(given[0], own[0])?
        );
        let content = matches!(
            self.converting().known_applied(binders[2])?,
            Some((Known::Content, ref given)) if given.len() == 1 && self.same(given[0], own[0])?
        );
        Ok(self
            .converting()
            .settled_head(binders[0])?
            .sort_parts()
            .is_some()
            && at
            && content
            && self.converting().known_head(binders[3])? == Some(Known::Part)
            && matches!(
                self.converting().settled_head(result)?.sort_parts(),
                Some((Some(Class::Tracked), _))
            ))
    }

    /// Whether a member is `View(T, N)`: a `type` of two parameters and
    /// one constructor, whose first field is `function (x: T) -> N`, the
    /// number of a value, which the row of `Equal` at a declared former
    /// reads (`equality.rs`, `row_of_view`). O(its binders).
    fn is_view(&mut self, global: Global) -> Rule<bool> {
        let Some((_, 2)) = self.former_type(global)? else {
            return Ok(false);
        };
        let [constructor] = self.constructor_types(global)?[..] else {
            return Ok(false);
        };
        if self
            .converting()
            .settled_head(constructor)?
            .function_type()
            .is_none()
        {
            return Ok(false);
        }
        let mut telescope = self.converting().telescope(constructor)?;
        if telescope.count() < 3 {
            return Ok(false);
        }
        let of = Value::from(self.converting().bind(&mut telescope)?);
        let system = Value::from(self.converting().bind(&mut telescope)?);
        let number = self.converting().parameter(&telescope)?;
        let Some((types, _, result)) = self.opened_binders(number, 1)? else {
            return Ok(false);
        };
        Ok(self.same(types[0], of)? && self.same(result, system)?)
    }

    /// Whether a member is the instance of `View` at `former`
    /// (`Known::ViewOf`): its type, past the binders of the former in
    /// order, is `View` at the former applied to them, and a number system
    /// any. So the row of `Equal` applies it to the arguments of the former
    /// as they stand. O(the binders).
    fn is_view_instance(&mut self, global: Global, view: Global, former: Global) -> Rule<bool> {
        let declared = self.machine.type_by_rule(&self.writer, former)?;
        let arity = match self.converting().settled_head(declared)?.function_type() {
            Some(_) => self.converting().telescope(declared)?.count(),
            None => 0,
        };
        let mut type_ = self.machine.type_by_rule(&self.writer, global)?;
        let mut parameters = Vec::with_capacity(arity as usize);
        if self
            .converting()
            .settled_head(type_)?
            .function_type()
            .is_some()
        {
            let mut telescope = self.converting().telescope(type_)?;
            if telescope.count() != arity {
                return Ok(false);
            }
            parameters.extend(
                self.open_binders(&mut telescope)?
                    .into_iter()
                    .map(|(_, variable)| variable),
            );
            type_ = self.converting().result(&telescope)?;
        }
        if parameters.len() != arity as usize {
            return Ok(false);
        }
        let Some(trait_) = self
            .converting()
            .settled_head(type_)?
            .member_applied(self.machine.region())
        else {
            return Ok(false);
        };
        let given = trait_.given();
        if !self.machine.same_global(trait_.global(), view) || given.count() != 2 {
            return Ok(false);
        }
        let of = self.converting().argument_at(given, 0)?;
        let Some(node) = self
            .converting()
            .settled_head(of)?
            .member_applied(self.machine.region())
        else {
            return Ok(false);
        };
        if !self.machine.same_global(node.global(), former) {
            return Ok(false);
        }
        let arguments = node.given();
        if arguments.count() as usize != arity as usize {
            return Ok(false);
        }
        for (position, parameter) in parameters.into_iter().enumerate() {
            let argument = self.converting().argument_at(arguments, position as u32)?;
            let (Some(given), bound) =
                (self.converting().settled_head(argument)?.local(), parameter)
            else {
                return Ok(false);
            };
            if given != bound {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Checks that a member of the block in work has the shape of the
    /// known name it is stated to be; a member that states none stands.
    ///
    /// # Errors
    ///
    /// `KnownShape` where the shape is another, and what the rules
    /// refuse.
    pub(crate) fn stated_known(&mut self, member: Member) -> Rule<()> {
        let Some(known) = self.writer.known(member) else {
            return Ok(());
        };
        let root = self.machine.root();
        let global = self
            .machine
            .resolve(&self.writer, root, Target::Own(member));
        let holds = self.levels_aside(|check| check.known_holds(global, known))?;
        if holds {
            Ok(())
        } else {
            Err(Wrong::KnownShape.into())
        }
    }

    /// Whether a member stated `whole` or `size_of` is a definition,
    /// which the rules compute where they trust the walk of a judgment of
    /// memory to prove its definition (`Converting::definition_agrees`).
    /// There it only refuses, so a member of the wrong shape costs a fault
    /// and lets nothing pass; its type is the role's expected type,
    /// checked where the role is declared.
    fn is_definition(&self, global: Global) -> bool {
        self.machine
            .declaration(&self.writer, global)
            .and_then(Declaration::definition)
            .is_some()
    }

    // tidy(decides known_quotient): whether the declaration that states the role has its shape
    fn known_holds(&mut self, global: Global, known: Known) -> Rule<bool> {
        Ok(match known {
            Known::Instance { judgment, former } => {
                let former = self.converting().companion(global, former)?;
                self.is_instance(global, judgment, former)?
            }
            Known::View => self.is_view(global)?,
            Known::ViewOf { view, former } => {
                let view = self.converting().companion(global, view)?;
                let former = self.converting().companion(global, former)?;
                self.converting()
                    .is_known(view, |known| known == Known::View)
                    && self.is_view_instance(global, view, former)?
            }
            Known::Unit => self.is_unit(global)?,
            Known::Empty => self.is_empty(global)?,
            Known::Equal { unit, empty } => {
                let unit = self.converting().companion(global, unit)?;
                let empty = self.converting().companion(global, empty)?;
                self.converting()
                    .is_known(unit, |known| known == Known::Unit)
                    && self
                        .converting()
                        .is_known(empty, |known| known == Known::Empty)
                    && self.is_equal(global)?
            }
            Known::Equivalent => self.is_equivalent(global)?,
            Known::Quotient { equivalent } => {
                let equivalent = self.converting().companion(global, equivalent)?;
                self.converting()
                    .is_known(equivalent, |known| known == Known::Equivalent)
                    && self.is_quotient(global, equivalent)?
            }
            Known::Judged(judgment) => self.reads_a_property(global, judgment)?,
            Known::Fractional => self.is_fractional(global)?,
            Known::Divisible => self.is_divisible(global)?,
            Known::Shelled => self.is_shelled(global)?,
            Known::Former {
                table,
                memory,
                cells,
            } => {
                let cells = match cells {
                    Some([list, content]) => {
                        let list = self.converting().companion(global, list)?;
                        let content = self.converting().companion(global, content)?;
                        self.converting()
                            .is_known(list, |known| known == Known::List)
                            && self
                                .converting()
                                .is_known(content, |known| known == Known::Content)
                    }
                    None => true,
                };
                // The cells are stated of the `Array` alone, and always.
                cells
                    && cells_stated(table, cells_given(known))
                    && self.is_table_former(global, table)?
                    && self.is_memory_former(global, memory)?
            }
            Known::Layout => self.is_layout(global)?,
            Known::Lane => self.is_lane(global)?,
            Known::VectorLiteral => self.is_vector_literal(global)?,
            Known::Rep { layout } => {
                let layout = self.converting().companion(global, layout)?;
                self.converting()
                    .is_known(layout, |known| known == Known::Layout)
                    && self.is_rep(global)?
            }
            Known::RepWord { word, rep } => {
                let rep = self.converting().companion(global, rep)?;
                self.converting()
                    .is_known(rep, |known| matches!(known, Known::Rep { .. }))
                    && self.is_rep_word(global, word)?
            }
            Known::Allocates => self.is_allocator(global)?,
            Known::StaticAddress => self.is_static_address(global)?,
            Known::AtOffset => self.is_address_at_offset(
                global,
                luminus_rules_conversion::addresses::AT_OFFSET_BINDERS,
            )?,
            Known::Retype => self.is_address_at_offset(
                global,
                luminus_rules_conversion::addresses::RETYPE_BINDERS,
            )?,
            Known::WithAddress => self.is_address_moved(global)?,
            Known::Outer => self.is_outer(global)?,
            Known::Packing { packs, unaligned } => {
                let unaligned = self.converting().companion(global, unaligned)?;
                self.converting().is_known(unaligned, |known| {
                    matches!(
                        known,
                        Known::Former {
                            table: Some(luminus_terms::Table::Unaligned),
                            ..
                        }
                    )
                }) && self.is_packing(global, unaligned, packs)?
            }
            Known::FromBits { bits_of } => {
                let bits_of = self.converting().companion(global, bits_of)?;
                self.converting().is_known(bits_of, |known| {
                    matches!(
                        known,
                        Known::NumberOf {
                            number: NumberOf::Bits,
                            ..
                        }
                    )
                }) && self.is_from_bits(global)?
            }
            Known::Depth { natural } => {
                let natural = self.converting().companion(global, natural)?;
                self.converting()
                    .is_known(natural, |known| known == Known::Natural)
                    && self.is_depth(global, natural)?
            }
            Known::Nodes { natural } => {
                let natural = self.converting().companion(global, natural)?;
                self.converting()
                    .is_known(natural, |known| known == Known::Natural)
                    && self.is_nodes(global, natural)?
            }
            Known::Computes { equal } => {
                let equal = self.converting().companion(global, equal)?;
                self.converting()
                    .is_known(equal, |known| matches!(known, Known::Equal { .. }))
                    && self.is_computes(global, equal)?
            }
            Known::Gives => self.is_gives(global)?,
            Known::Natural => self.is_natural(global)?,
            Known::Integer { natural } => {
                let natural = self.converting().companion(global, natural)?;
                self.converting()
                    .is_known(natural, |known| known == Known::Natural)
                    && self.is_integer(global, natural)?
            }
            Known::List => self.is_list(global)?,
            Known::Content => self.is_content(global)?,
            Known::Effects => self.is_effects(global)?,
            Known::Progressed => self.is_progressed(global)?,
            Known::Event | Known::Exited => self.is_former_of(global, 0)?,
            Known::Result => self.is_former_of(global, 2)?,
            Known::ArrayLength => self.is_array_length(global)?,
            Known::ListFunction {
                function,
                list,
                natural,
            } => {
                let list = self.converting().companion(global, list)?;
                let natural = self.converting().companion(global, natural)?;
                self.converting()
                    .is_known(list, |known| known == Known::List)
                    && self
                        .converting()
                        .is_known(natural, |known| known == Known::Natural)
                    && match function {
                        ListFunction::Replicate => self.is_replicate(global, list, natural)?,
                        ListFunction::Take => self.is_cut_of_a_list(global, true, list, natural)?,
                        ListFunction::Drop => {
                            self.is_cut_of_a_list(global, false, list, natural)?
                        }
                        ListFunction::Length => self.is_length(global, list, natural)?,
                    }
            }
            Known::Whole | Known::SizeOf => self.is_definition(global),
            Known::Frame => self.is_frame(global)?,
            Known::StaticCell => self.is_static_cell(global)?,
            Known::Obligations { list } => {
                let list = self.converting().companion(global, list)?;
                self.converting()
                    .is_known(list, |known| known == Known::List)
                    && self.is_obligations(global, list)?
            }
            Known::Waited { obligations } => {
                let obligations = self.converting().companion(global, obligations)?;
                self.converting().is_known(obligations, |known| {
                    matches!(known, Known::Obligations { .. })
                }) && self.is_waited(global, obligations)?
            }
            Known::EndCell => self.is_end_cell(global)?,
            Known::Held => self
                .machine
                .declaration(&self.writer, global)
                .and_then(Declaration::external)
                .is_some(),
            Known::Opened => self.is_opened(global)?,
            Known::Mask { first, bound } => {
                let first = self.converting().companion(global, first)?;
                let bound = self.converting().companion(global, bound)?;
                self.is_mask(global, first, bound)?
            }
            Known::Device => self.is_device(global)?,
            Known::Instruction(instruction) => self.is_instruction(global, instruction)?,
            Known::Sign => self.is_enumeration(global, 2)?,
            Known::Width => self.is_enumeration(global, 4)?,
            Known::Part | Known::Rational => self.is_part(global)?,
            Known::Fraction {
                of,
                top,
                bottom,
                signed,
            } => {
                let of = self.converting().companion(global, of)?;
                let top = self.converting().companion(global, top)?;
                let bottom = self.converting().companion(global, bottom)?;
                self.is_fraction(global, [of, top, bottom], signed)?
            }
            Known::FractionLaw { law, of } => {
                let of = self.converting().companion(global, of)?;
                self.converting().stated_law(global, law, of)?
            }
            Known::FixedInteger { sign, width } => {
                let sign = self.converting().companion(global, sign)?;
                let width = self.converting().companion(global, width)?;
                self.converting()
                    .is_known(sign, |known| known == Known::Sign)
                    && self
                        .converting()
                        .is_known(width, |known| known == Known::Width)
                    && self.is_fixed_integer(global, sign, width)?
            }
            Known::Operation { operation, of } => {
                let of = self.converting().companion(global, of)?;
                self.stated_operation(global, operation, of)?
            }
            Known::NumberOf { number, of } => {
                let of = self.converting().companion(global, of)?;
                self.stated_number(global, number, of)?
            }
        })
    }

    /// Whether a member stated to be an operation of the number system
    /// `of` is that operation. The check follows how the system is
    /// built: an operation the `Natural` computes in binary, at the
    /// binders the machine computes it at, by the equations that define
    /// it (`stated_computed`); any other of the `Natural` or the
    /// `Integer`, as the difference that holds its proof, by the reading
    /// (`luminus_rules_conversion`, `stated_laws.rs`, `stated_by_reading`); one of a fraction type, by
    /// its body (`stated_fraction_function`, `stated_fraction_order`).
    fn stated_operation(&mut self, global: Global, operation: Operation, of: Global) -> Rule<bool> {
        let computed = match luminus_values::numbers::computed_operands(operation) {
            Some((first, operands)) => {
                let type_ = self.machine.type_by_rule(&self.writer, global)?;
                let binders = match self.converting().settled_head(type_)?.function_type() {
                    Some(_) => self.converting().telescope(type_)?.count(),
                    None => 0,
                };
                binders == first + operands
            }
            None => false,
        };
        Ok(match self.converting().known_name(of) {
            Some(Known::Natural) if computed => {
                // The definition alone answers for its equations.
                let computing = self.state_mut().compute(false);
                let holds = self.stated_computed(global, operation, of);
                self.state_mut().compute(computing);
                holds?
            }
            Some(Known::Natural | Known::Integer { .. }) => {
                self.converting().stated_by_reading(global, operation, of)?
            }
            Some(Known::Fraction { .. }) => match operation {
                Operation::Less => self.converting().stated_fraction_order(global, true, of)?,
                Operation::LessOrEqual { .. } => {
                    self.converting().stated_fraction_order(global, false, of)?
                }
                Operation::Sum
                | Operation::Difference
                | Operation::SignedDifference { .. }
                | Operation::Negation
                | Operation::Product { .. }
                | Operation::Half
                | Operation::Quotient
                | Operation::Remainder
                | Operation::FlooredQuotient
                | Operation::Modulo
                | Operation::Minimum
                | Operation::Maximum
                | Operation::Inverse
                | Operation::PowerOfTwo { .. }
                | Operation::QuotientCount
                | Operation::RemainderCount => self
                    .converting()
                    .stated_fraction_function(global, operation, of)?,
            },
            _ => false,
        })
    }

    /// Whether a member stated to be a view of a type into the number
    /// system `result` is that view: declared, of the type its rule
    /// reads.
    fn stated_number(&mut self, global: Global, view: NumberOf, result: Global) -> Rule<bool> {
        let fixed = match view {
            NumberOf::Bits => {
                // Declared, from a precision and a float to the `Natural`.
                return Ok(self
                    .converting()
                    .is_known(result, |known| known == Known::Natural)
                    && self.is_bits_of(global)?);
            }
            NumberOf::Natural { fixed } | NumberOf::Integer { fixed } => fixed,
        };
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let signed = matches!(view, NumberOf::Integer { .. });
        {
            // Declared, from an integer of a fixed type to its number.
            let of = if signed {
                self.converting()
                    .is_known(result, |known| matches!(known, Known::Integer { .. }))
            } else {
                self.converting()
                    .is_known(result, |known| known == Known::Natural)
            };
            let fixed = self.converting().companion(global, fixed)?;
            if !(of
                && self
                    .converting()
                    .is_known(fixed, |known| matches!(known, Known::FixedInteger { .. }))
                && self
                    .machine
                    .declaration(&self.writer, global)
                    .and_then(Declaration::external)
                    .is_some())
            {
                return Ok(false);
            }
            // `function (width: Width, x: FixedInteger(.Unsigned, width))
            // -> Natural`, or `function (sign: Sign, width: Width, x:
            // FixedInteger(sign, width)) -> Integer`: the row of two
            // such integers calls it at the arguments of their type
            // (`equality.rs`).
            let Some(Known::FixedInteger { sign, width }) = self.converting().known_name(fixed)
            else {
                return Ok(false);
            };
            let (sign, width) = (
                self.converting().companion(fixed, sign)?,
                self.converting().companion(fixed, width)?,
            );
            let Some((types, variables, to)) = self.opened_binders(type_, 2 + u32::from(signed))?
            else {
                return Ok(false);
            };
            let keys = match signed {
                true => {
                    if !(self.is_bare(types[0], sign)? && self.is_bare(types[1], width)?) {
                        return Ok(false);
                    }
                    [variables[0], variables[1]]
                }
                false => {
                    if !self.is_bare(types[0], width)? {
                        return Ok(false);
                    }
                    // The unsigned sign, with no argument.
                    let sign = self.state_mut().by_rule(sign)?;
                    let number = crate::enumerations::Sign::Unsigned.number();
                    let Some(unsigned) =
                        self.machine.constructor_mention(&self.writer, sign, number)
                    else {
                        return Ok(false);
                    };
                    let unsigned = {
                        self.machine
                            .member_at(&self.writer, RigidNode::new(unsigned, None))
                    }?;
                    [unsigned, variables[0]]
                }
            };
            let last = types[types.len() - 1];
            Ok(self.is_at(last, fixed, &keys)? && self.is_bare(to, result)?)
        }
    }

    /// Whether a member stated to be an operation the `Natural` computes
    /// in binary is that operation: its type, and the equations that
    /// define it on `.Zero` and `.Successor` (`numbers.rs`), each
    /// compared on variables by conversion while nothing is computed in
    /// binary.
    fn stated_computed(
        &mut self,
        global: Global,
        operation: Operation,
        natural: Global,
    ) -> Rule<bool> {
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::definition)
            .is_some()
        {
            return Ok(false);
        }
        let Some((_, operands)) = luminus_values::numbers::computed_operands(operation) else {
            return Ok(false);
        };
        let Some((types, _, result)) = self.opened_binders(type_, operands)? else {
            return Ok(false);
        };
        for type_ in types {
            if !self.is_bare(type_, natural)? {
                return Ok(false);
            }
        }
        // The sum a product and a power of two go by is itself the sum
        // of this `Natural`.
        let sum_of = |check: &mut Self, sum: Target| -> Rule<Option<Global>> {
            let sum = check.converting().companion(global, sum)?;
            let Some(Known::Operation {
                operation: Operation::Sum,
                of,
            }) = check.converting().known_name(sum)
            else {
                return Ok(None);
            };
            let of = check.converting().companion(sum, of)?;
            Ok(check.machine.same_global(of, natural).then_some(sum))
        };
        let of = self.state_mut().bare(natural)?;
        let type_ = Value::rigid(of);
        let of = self.machine.region()[of];
        let function = self.state_mut().defined(global)?;
        let zero = {
            self.machine.constructed(
                &self.writer,
                of,
                NaturalForm::Zero.number(),
                Arguments::NONE,
            )
        }?;
        let next = |check: &mut Self, value| {
            let arguments = check.state_mut().run_of(&[value]);
            {
                check.machine.constructed(
                    &check.writer,
                    of,
                    NaturalForm::Successor.number(),
                    arguments,
                )
            }
        };
        let at = |check: &mut Self, function, values: &[Value]| {
            let arguments = check.state_mut().run_of(values);
            check.machine.applied(&check.writer, function, arguments)
        };
        let [a, b, c, d] = [(); 4].map(|()| Value::from(self.state_mut().values().local(type_)));
        let (after_a, after_b) = (next(self, a)?, next(self, b)?);
        // Each equation is a pair of values that must convert.
        let mut equations = Vec::new();
        match operation {
            Operation::Sum => {
                if !self.is_bare(result, natural)? {
                    return Ok(false);
                }
                equations.push((at(self, function, &[zero, b])?, b));
                let inner = at(self, function, &[a, b])?;
                equations.push((at(self, function, &[after_a, b])?, next(self, inner)?));
            }
            Operation::Difference => {
                if !self.is_bare(result, natural)? {
                    return Ok(false);
                }
                equations.push((at(self, function, &[a, zero])?, a));
                equations.push((at(self, function, &[zero, after_b])?, zero));
                equations.push((
                    at(self, function, &[after_a, after_b])?,
                    at(self, function, &[a, b])?,
                ));
            }
            Operation::Half => {
                if !self.is_bare(result, natural)? {
                    return Ok(false);
                }
                let one = next(self, zero)?;
                let two_more = next(self, after_a)?;
                equations.push((at(self, function, &[zero])?, zero));
                equations.push((at(self, function, &[one])?, zero));
                let inner = at(self, function, &[a])?;
                equations.push((at(self, function, &[two_more])?, next(self, inner)?));
            }
            Operation::Product { sum } => {
                let Some(sum) = sum_of(self, sum)? else {
                    return Ok(false);
                };
                if !self.is_bare(result, natural)? {
                    return Ok(false);
                }
                let sum = self.state_mut().defined(sum)?;
                equations.push((at(self, function, &[zero, b])?, zero));
                let inner = at(self, function, &[a, b])?;
                equations.push((
                    at(self, function, &[after_a, b])?,
                    at(self, sum, &[b, inner])?,
                ));
            }
            Operation::PowerOfTwo { sum } => {
                let Some(sum) = sum_of(self, sum)? else {
                    return Ok(false);
                };
                if !self.is_bare(result, natural)? {
                    return Ok(false);
                }
                let sum = self.state_mut().defined(sum)?;
                equations.push((at(self, function, &[zero])?, next(self, zero)?));
                let inner = at(self, function, &[a])?;
                equations.push((
                    at(self, function, &[after_a])?,
                    at(self, sum, &[inner, inner])?,
                ));
            }
            Operation::QuotientCount => {
                if !self.is_bare(result, natural)? {
                    return Ok(false);
                }
                // `b` is the divisor less one, `c` the count, `d` the
                // countdown.
                let (after_c, after_d) = (next(self, c)?, next(self, d)?);
                equations.push((at(self, function, &[zero, b, c, d])?, c));
                equations.push((
                    at(self, function, &[after_a, b, c, zero])?,
                    at(self, function, &[a, b, after_c, b])?,
                ));
                equations.push((
                    at(self, function, &[after_a, b, c, after_d])?,
                    at(self, function, &[a, b, c, d])?,
                ));
            }
            Operation::RemainderCount => {
                if !self.is_bare(result, natural)? {
                    return Ok(false);
                }
                let after_c = next(self, c)?;
                equations.push((at(self, function, &[zero, b, c])?, c));
                equations.push((
                    at(self, function, &[after_a, b, zero])?,
                    at(self, function, &[a, b, b])?,
                ));
                equations.push((
                    at(self, function, &[after_a, b, after_c])?,
                    at(self, function, &[a, b, c])?,
                ));
            }
            Operation::LessOrEqual { unit, empty } => {
                let (unit, empty) = (
                    self.converting().companion(global, unit)?,
                    self.converting().companion(global, empty)?,
                );
                if !(self
                    .converting()
                    .is_known(unit, |known| known == Known::Unit)
                    && self
                        .converting()
                        .is_known(empty, |known| known == Known::Empty)
                    && self.is_proposition_sort(result)?)
                {
                    return Ok(false);
                }
                let (unit, empty) = (self.bare_type(unit)?, self.bare_type(empty)?);
                equations.push((at(self, function, &[zero, b])?, unit));
                equations.push((at(self, function, &[after_a, zero])?, empty));
                equations.push((
                    at(self, function, &[after_a, after_b])?,
                    at(self, function, &[a, b])?,
                ));
            }
            Operation::SignedDifference { integer } => {
                let integer = self.converting().companion(global, integer)?;
                let Some(Known::Integer {
                    natural: of_integer,
                }) = self.converting().known_name(integer)
                else {
                    return Ok(false);
                };
                let of_integer = self.converting().companion(integer, of_integer)?;
                if !(self.machine.same_global(of_integer, natural)
                    && self.is_bare(result, integer)?)
                {
                    return Ok(false);
                }
                let integer = self.state_mut().bare(integer)?;
                let integer = self.machine.region()[integer];
                let signed = |check: &mut Self, constructor, value| {
                    let arguments = check.state_mut().run_of(&[value]);
                    {
                        check
                            .machine
                            .constructed(&check.writer, integer, constructor, arguments)
                    }
                };
                let non_negative = IntegerForm::NonNegative.number();
                let negative = IntegerForm::Negative.number();
                equations.push((
                    at(self, function, &[a, zero])?,
                    signed(self, non_negative, a)?,
                ));
                equations.push((
                    at(self, function, &[zero, after_b])?,
                    signed(self, negative, b)?,
                ));
                equations.push((
                    at(self, function, &[after_a, after_b])?,
                    at(self, function, &[a, b])?,
                ));
            }
            Operation::Negation
            | Operation::Quotient
            | Operation::Remainder
            | Operation::FlooredQuotient
            | Operation::Modulo
            | Operation::Minimum
            | Operation::Maximum
            | Operation::Inverse
            | Operation::Less => return Ok(false),
        }
        for (left, right) in equations {
            if !self.same(left, right)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A `type` of no binder as a value, mentioned by a rule.
    fn bare_type(&mut self, global: Global) -> Result<Value, Wrong> {
        let root = self.machine.root();
        self.converting().known_value(global, root)
    }

    /// Whether a type is a member alone.
    fn is_bare(&mut self, type_: Value, global: Global) -> Rule<bool> {
        self.is_at(type_, global, &[])
    }

    /// A `type` of no binder and two constructors, the first of no
    /// field and the second of one field of the type itself.
    fn is_natural(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 0)) = self.former_type(global)? else {
            return Ok(false);
        };
        if self
            .converting()
            .settled_head(type_)?
            .sort_parts()
            .is_none()
        {
            return Ok(false);
        }
        let types = self.constructor_types(global)?;
        if types.len() != NaturalForm::NAMES.len() {
            return Ok(false);
        }
        let (Some(&zero), Some(&successor)) = (
            NaturalForm::Zero.number().item(&types),
            NaturalForm::Successor.number().item(&types),
        ) else {
            return Ok(false);
        };
        if !self.is_bare(zero, global)? {
            return Ok(false);
        }
        let Some((types, _, result)) = self.opened_binders(successor, 1)? else {
            return Ok(false);
        };
        Ok(self.is_bare(types[0], global)? && self.is_bare(result, global)?)
    }

    /// A `type` of no binder.
    fn is_part(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 0)) = self.former_type(global)? else {
            return Ok(false);
        };
        Ok(self
            .converting()
            .settled_head(type_)?
            .sort_parts()
            .is_some())
    }

    /// `of` a `type` of no binder, with `top` of it to its numbers, the
    /// `Integer` where `signed` and the `Natural` otherwise, `bottom` of
    /// it to the `Natural`, and the member `fraction` of those two to it.
    fn is_fraction(
        &mut self,
        fraction: Global,
        [global, top, bottom]: [Global; 3],
        signed: bool,
    ) -> Rule<bool> {
        let Some((type_, 0)) = self.former_type(global)? else {
            return Ok(false);
        };
        if self
            .converting()
            .settled_head(type_)?
            .sort_parts()
            .is_none()
        {
            return Ok(false);
        }
        let number = |check: &mut Self, type_: Value, signed: bool| {
            Ok::<_, Refusal>(match check.converting().known_head(type_)? {
                Some(Known::Natural) => !signed,
                Some(Known::Integer { .. }) => signed,
                _ => false,
            })
        };
        for (member, signed) in [(top, signed), (bottom, false)] {
            let type_ = self.machine.type_by_rule(&self.writer, member)?;
            let Some((types, _, result)) = self.opened_binders(type_, 1)? else {
                return Ok(false);
            };
            if !(self.is_bare(types[0], global)? && number(self, result, signed)?) {
                return Ok(false);
            }
        }
        let type_ = self.machine.type_by_rule(&self.writer, fraction)?;
        let Some((types, _, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        Ok(number(self, types[0], signed)?
            && number(self, types[1], false)?
            && self.is_bare(result, global)?)
    }

    /// A `type` of no binder and two constructors, each of one field of
    /// `natural`.
    fn is_integer(&mut self, global: Global, natural: Global) -> Rule<bool> {
        let Some((type_, 0)) = self.former_type(global)? else {
            return Ok(false);
        };
        if self
            .converting()
            .settled_head(type_)?
            .sort_parts()
            .is_none()
        {
            return Ok(false);
        }
        let constructors = self.constructor_types(global)?;
        if constructors.len() != 2 {
            return Ok(false);
        }
        for constructor in constructors {
            let Some((types, _, result)) = self.opened_binders(constructor, 1)? else {
                return Ok(false);
            };
            if !(self.is_bare(types[0], natural)? && self.is_bare(result, global)?) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A `type` of one parameter, a type, and two constructors: the
    /// first of no field, the second of a value of the parameter and of
    /// a value of the type at it.
    fn is_list(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 1)) = self.former_type(global)? else {
            return Ok(false);
        };
        let Some((types, _, result)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        if !(self
            .converting()
            .settled_head(types[0])?
            .sort_parts()
            .is_some()
            && self
                .converting()
                .settled_head(result)?
                .sort_parts()
                .is_some())
        {
            return Ok(false);
        }
        // The shape of each constructor is checked at its number in the
        // table every rule reads a list through.
        let types = self.constructor_types(global)?;
        if types.len() != ListForm::NAMES.len() {
            return Ok(false);
        }
        let (Some(&empty), Some(&prepend)) = (
            ListForm::Nil.number().item(&types),
            ListForm::Prepend.number().item(&types),
        ) else {
            return Ok(false);
        };
        let Some((_, own, result)) = self.opened_binders(empty, 1)? else {
            return Ok(false);
        };
        if !self.is_at(result, global, &[own[0]])? {
            return Ok(false);
        }
        let Some((types, own, result)) = self.opened_binders(prepend, 3)? else {
            return Ok(false);
        };
        Ok(self.same(types[1], own[0])?
            && self.is_at(types[2], global, &[own[0]])?
            && self.is_at(result, global, &[own[0]])?)
    }

    /// `Content`: a `type` of one parameter, a type, and two
    /// constructors, the first of no field and the second of one of the
    /// parameter.
    fn is_content(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 1)) = self.former_type(global)? else {
            return Ok(false);
        };
        let Some((types, _, result)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        if !(self
            .converting()
            .settled_head(types[0])?
            .sort_parts()
            .is_some()
            && self
                .converting()
                .settled_head(result)?
                .sort_parts()
                .is_some())
        {
            return Ok(false);
        }
        use crate::enumerations::ContentForm;
        let types = self.constructor_types(global)?;
        if types.len() != ContentForm::NAMES.len() {
            return Ok(false);
        }
        let (Some(&empty), Some(&initialized)) = (
            ContentForm::Uninitialized.number().item(&types),
            ContentForm::Initialized.number().item(&types),
        ) else {
            return Ok(false);
        };
        let Some((_, own, result)) = self.opened_binders(empty, 1)? else {
            return Ok(false);
        };
        if !self.is_at(result, global, &[own[0]])? {
            return Ok(false);
        }
        let Some((types, own, result)) = self.opened_binders(initialized, 2)? else {
            return Ok(false);
        };
        Ok(self.same(types[1], own[0])? && self.is_at(result, global, &[own[0]])?)
    }

    /// `array_length`: a declared function of a type, a `Natural` and
    /// an `Array` of them, to an `Equal` at the `Natural` whose right
    /// side is the second binder.
    fn is_array_length(&mut self, global: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, own, result)) = self.opened_binders(type_, 3)? else {
            return Ok(false);
        };
        if !(self
            .converting()
            .settled_head(types[0])?
            .sort_parts()
            .is_some()
            && self.converting().known_head(types[1])? == Some(Known::Natural))
        {
            return Ok(false);
        }
        let Some((
            Known::Former {
                table: Some(Table::Array),
                ..
            },
            array,
        )) = self.converting().known_applied(types[2])?
        else {
            return Ok(false);
        };
        if !(array.len() == 2 && self.same(array[0], own[0])? && self.same(array[1], own[1])?) {
            return Ok(false);
        }
        let Some((Known::Equal { .. }, equal)) = self.converting().known_applied(result)? else {
            return Ok(false);
        };
        Ok(equal.len() == 3
            && self.converting().known_head(equal[0])? == Some(Known::Natural)
            && self.same(equal[2], own[1])?)
    }

    /// `replicate`: a definition of a type, a `Natural` and a `T`, to a
    /// `List(T)`, that is the list of `count` copies of the item: at
    /// `.Zero` the empty list, and at `.Successor(a)` the item before the
    /// copies at `a`, each compared on variables by conversion. An array
    /// that repeats an item a count that is no closed number is that list
    /// (`operands.rs`, `repeated_step`), and at a closed count the list
    /// is the repeat literal (`luminus_values`, `lists.rs`), so the
    /// equations are what makes each one.
    fn is_replicate(&mut self, global: Global, list: Global, natural: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::definition)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, own, result)) = self.opened_binders(type_, 3)? else {
            return Ok(false);
        };
        if self
            .converting()
            .settled_head(types[0])?
            .sort_parts()
            .is_none()
            || !self.is_at(types[1], natural, &[])?
            || !self.same(types[2], own[0])?
            || !self.is_at(result, list, &[own[0]])?
        {
            return Ok(false);
        }
        let (natural, list) = (
            self.converting().settled_head(types[1])?,
            self.converting().settled_head(result)?,
        );
        let region = self.machine.region();
        let (Some(natural), Some(list)) =
            (natural.member_applied(region), list.member_applied(region))
        else {
            return Ok(false);
        };
        let (element, item) = (own[0], own[2]);
        let count = Value::from(self.state_mut().values().local(types[1]));
        let function = self.state_mut().defined(global)?;
        let at = |check: &mut Self, values: &[Value]| {
            let arguments = check.state_mut().run_of(values);
            check.machine.applied(&check.writer, function, arguments)
        };
        let built = |check: &mut Self, of, number, values: &[Value]| {
            let arguments = check.state_mut().run_of(values);
            check
                .machine
                .constructed(&check.writer, of, number, arguments)
        };
        let zero = built(self, natural, NaturalForm::Zero.number(), &[])?;
        let after = built(self, natural, NaturalForm::Successor.number(), &[count])?;
        let none = at(self, &[element, zero, item])?;
        let empty = built(self, list, ListForm::Nil.number(), &[element])?;
        let more = at(self, &[element, after, item])?;
        let fewer = at(self, &[element, count, item])?;
        let prepended = built(
            self,
            list,
            ListForm::Prepend.number(),
            &[element, item, fewer],
        )?;
        Ok(self.same(none, empty)? && self.same(more, prepended)?)
    }

    /// `length`: a definition of a type and a `List(T)` to a `Natural`,
    /// that is the count of the items: `.Zero` at the empty list, and at
    /// `.Prepend(x, xs)` the `.Successor` of the length of `xs`, each
    /// compared on variables by conversion. With the equations of
    /// `replicate`, the length of a repeat at a closed count is the
    /// count, which is what evaluation reads it as (`luminus_values`,
    /// `lists.rs`).
    fn is_length(&mut self, global: Global, list: Global, natural: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::definition)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, own, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        if self
            .converting()
            .settled_head(types[0])?
            .sort_parts()
            .is_none()
            || !self.is_at(result, natural, &[])?
        {
            return Ok(false);
        }
        let element = own[0];
        if !self.is_at(types[1], list, &[element])? {
            return Ok(false);
        }
        let (natural, list) = (
            self.converting().settled_head(result)?,
            self.converting().settled_head(types[1])?,
        );
        let region = self.machine.region();
        let (Some(natural), Some(list)) =
            (natural.member_applied(region), list.member_applied(region))
        else {
            return Ok(false);
        };
        let item = Value::from(self.state_mut().values().local(element));
        let items = Value::from(self.state_mut().values().local(types[1]));
        let function = self.state_mut().defined(global)?;
        let at = |check: &mut Self, values: &[Value]| {
            let arguments = check.state_mut().run_of(values);
            check.machine.applied(&check.writer, function, arguments)
        };
        let built = |check: &mut Self, of, number, values: &[Value]| {
            let arguments = check.state_mut().run_of(values);
            check
                .machine
                .constructed(&check.writer, of, number, arguments)
        };
        let zero = built(self, natural, NaturalForm::Zero.number(), &[])?;
        let empty = built(self, list, ListForm::Nil.number(), &[element])?;
        let prepended = built(
            self,
            list,
            ListForm::Prepend.number(),
            &[element, item, items],
        )?;
        let fewer = at(self, &[element, items])?;
        let after = built(self, natural, NaturalForm::Successor.number(), &[fewer])?;
        let equations = [
            (at(self, &[element, empty])?, zero),
            (at(self, &[element, prepended])?, after),
        ];
        for (left, right) in equations {
            if !self.same(left, right)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `take` (`front`) or `drop`: a definition of a type, a `Natural`
    /// and a `List(T)` to a `List(T)`, that is the first `count` items of
    /// the list, or the items after them. At `.Zero`, the empty list or
    /// the list; at `.Successor(m)` of the empty list, the empty list; and
    /// at `.Successor(m)` of `.Prepend(x, xs)`, `x` before the cut of `xs`
    /// at `m`, or that cut alone, each compared on variables by
    /// conversion. With the equations of `replicate`, a cut of a repeat
    /// at a closed count is the repeat of the count it keeps, which is
    /// what evaluation reads it as (`luminus_values`, `lists.rs`).
    fn is_cut_of_a_list(
        &mut self,
        global: Global,
        front: bool,
        list: Global,
        natural: Global,
    ) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::definition)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, own, result)) = self.opened_binders(type_, 3)? else {
            return Ok(false);
        };
        if self
            .converting()
            .settled_head(types[0])?
            .sort_parts()
            .is_none()
            || !self.is_at(types[1], natural, &[])?
        {
            return Ok(false);
        }
        let element = own[0];
        if !(self.is_at(types[2], list, &[element])? && self.is_at(result, list, &[element])?) {
            return Ok(false);
        }
        let (natural, list) = (
            self.converting().settled_head(types[1])?,
            self.converting().settled_head(result)?,
        );
        let region = self.machine.region();
        let (Some(natural), Some(list)) =
            (natural.member_applied(region), list.member_applied(region))
        else {
            return Ok(false);
        };
        let count = Value::from(self.state_mut().values().local(types[1]));
        let item = Value::from(self.state_mut().values().local(element));
        let items = Value::from(self.state_mut().values().local(types[2]));
        let function = self.state_mut().defined(global)?;
        let at = |check: &mut Self, values: &[Value]| {
            let arguments = check.state_mut().run_of(values);
            check.machine.applied(&check.writer, function, arguments)
        };
        let built = |check: &mut Self, of, number, values: &[Value]| {
            let arguments = check.state_mut().run_of(values);
            check
                .machine
                .constructed(&check.writer, of, number, arguments)
        };
        let zero = built(self, natural, NaturalForm::Zero.number(), &[])?;
        let after = built(self, natural, NaturalForm::Successor.number(), &[count])?;
        let empty = built(self, list, ListForm::Nil.number(), &[element])?;
        let prepended = built(
            self,
            list,
            ListForm::Prepend.number(),
            &[element, item, items],
        )?;
        let fewer = at(self, &[element, count, items])?;
        let (none, kept) = match front {
            true => {
                let kept = built(
                    self,
                    list,
                    ListForm::Prepend.number(),
                    &[element, item, fewer],
                )?;
                (empty, kept)
            }
            false => (items, fewer),
        };
        let equations = [
            (at(self, &[element, zero, items])?, none),
            (at(self, &[element, after, empty])?, empty),
            (at(self, &[element, after, prepended])?, kept),
        ];
        for (left, right) in equations {
            if !self.same(left, right)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `Frame`: a declared former of a type and an address of it to the
    /// `tracked` sort.
    fn is_frame(&mut self, global: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, own, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        let pointer = matches!(
            self.converting().known_applied(types[1])?,
            Some((Known::Former { table: Some(Table::Address), .. }, ref given))
                if given.len() == 1 && self.same(given[0], own[0])?
        );
        Ok(self
            .converting()
            .settled_head(types[0])?
            .sort_parts()
            .is_some()
            && pointer
            && matches!(
                self.converting().settled_head(result)?.sort_parts(),
                Some((Some(luminus_terms::Class::Tracked), _))
            ))
    }

    /// `static`: a declared function of two binders, a sort and a value
    /// of it, to the known address of a cell of that type.
    fn is_static_cell(&mut self, global: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, own, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        let pointer = matches!(
            self.converting().known_applied(result)?,
            Some((Known::Former { table: Some(Table::Address), .. }, ref given))
                if given.len() == 1 && self.same(given[0], own[0])?
        );
        Ok(self
            .converting()
            .settled_head(types[0])?
            .sort_parts()
            .is_some()
            && self.same(types[1], own[0])?
            && pointer)
    }

    /// `Obligations(thread, owed)`: a declared former of two binders, the
    /// second a `List` of `list`, to a `tracked` sort.
    fn is_obligations(&mut self, global: Global, list: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, _, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        let owed = match self
            .converting()
            .settled_head(types[1])?
            .member_applied(self.machine.region())
        {
            Some(node) => self.machine.same_global(node.global(), list),
            None => false,
        };
        Ok(owed
            && matches!(
                self.converting().settled_head(result)?.sort_parts(),
                Some((Some(luminus_terms::Class::Tracked), _))
            ))
    }

    /// `end_cell`: a declared function to `Unit` with a binder of a
    /// `Frame`.
    fn is_end_cell(&mut self, global: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, _, result)) = self.opened_binders(type_, 4)? else {
            return Ok(false);
        };
        let mut marks = 0;
        for type_ in types {
            if matches!(self.converting().known_head(type_)?, Some(Known::Frame)) {
                marks += 1;
            }
        }
        Ok(marks == 1 && self.converting().known_head(result)? == Some(Known::Unit))
    }

    /// A `type` of no binder whose constructors, that many, have no
    /// field.
    fn is_enumeration(&mut self, global: Global, count: usize) -> Rule<bool> {
        let Some((_, 0)) = self.former_type(global)? else {
            return Ok(false);
        };
        let constructors = self.constructor_types(global)?;
        if constructors.len() != count {
            return Ok(false);
        }
        for constructor in constructors {
            if !self.is_bare(constructor, global)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `Opened`: a declared former to a `tracked` sort of two binders or
    /// more, the one at 1 of a `type` of no binder and three
    /// constructors, the first of no field, the second of one, and the
    /// third of one `List`: the kinds `.Atomic`, `.Local(thread)` and
    /// `.Sequential(cells)` of an invariant.
    fn is_opened(&mut self, global: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        if self
            .converting()
            .settled_head(type_)?
            .function_type()
            .is_none()
        {
            return Ok(false);
        }
        let count = self.converting().telescope(type_)?.count();
        if count < 2 {
            return Ok(false);
        }
        let Some((types, _, result)) = self.opened_binders(type_, count)? else {
            return Ok(false);
        };
        if !matches!(
            self.converting().settled_head(result)?.sort_parts(),
            Some((Some(Class::Tracked), _))
        ) {
            return Ok(false);
        }
        let Some(rigid) = self
            .converting()
            .settled_head(types[1])?
            .member_applied(self.machine.region())
        else {
            return Ok(false);
        };
        let kind = rigid.global();
        let Some((_, 0)) = self.former_type(kind)? else {
            return Ok(false);
        };
        if !self.is_bare(types[1], kind)? {
            return Ok(false);
        }
        let types = self.constructor_types(kind)?;
        if types.len() != InvariantKind::NAMES.len() {
            return Ok(false);
        }
        let (Some(&atomic), Some(&local), Some(&sequential)) = (
            InvariantKind::Atomic.number().item(&types),
            InvariantKind::Local.number().item(&types),
            InvariantKind::Sequential.number().item(&types),
        ) else {
            return Ok(false);
        };
        if !self.is_bare(atomic, kind)? {
            return Ok(false);
        }
        for (constructor, list) in [(local, false), (sequential, true)] {
            let Some((fields, _, result)) = self.opened_binders(constructor, 1)? else {
                return Ok(false);
            };
            if !self.is_bare(result, kind)?
                || (list && self.converting().known_head(fields[0])? != Some(Known::List))
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `Mask(thread, bound)`: a declared former of two binders to a
    /// `tracked` sort; `first` a declared value of the type of the first,
    /// and `bound` the `type` of the second, of no binder, whose
    /// constructors are those of `BoundForm`: `.Top` of no field, `.At`
    /// of one.
    fn is_mask(&mut self, global: Global, first: Global, bound: Global) -> Rule<bool> {
        for declared in [global, first] {
            if !self
                .machine
                .declaration(&self.writer, declared)
                .and_then(Declaration::external)
                .is_some()
            {
                return Ok(false);
            }
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, _, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        if !matches!(
            self.converting().settled_head(result)?.sort_parts(),
            Some((Some(Class::Tracked), _))
        ) {
            return Ok(false);
        }
        let thread = self.machine.type_by_rule(&self.writer, first)?;
        if !self.same(thread, types[0])? {
            return Ok(false);
        }
        let Some((_, 0)) = self.former_type(bound)? else {
            return Ok(false);
        };
        if !self.is_bare(types[1], bound)? {
            return Ok(false);
        }
        let constructors = self.constructor_types(bound)?;
        if constructors.len() != BoundForm::NAMES.len() {
            return Ok(false);
        }
        let (Some(&top), Some(&at)) = (
            BoundForm::Top.number().item(&constructors),
            BoundForm::At.number().item(&constructors),
        ) else {
            return Ok(false);
        };
        Ok(self.is_bare(top, bound)?
            && matches!(self.opened_binders(at, 1)?, Some((_, _, result)) if self.is_bare(result, bound)?))
    }

    /// `Device(T, at, part)`: a `type` of three parameters, a sort, a
    /// `Pointer` of it and a `Part`, to a `tracked` sort.
    fn is_device(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 3)) = self.former_type(global)? else {
            return Ok(false);
        };
        let Some((types, own, result)) = self.opened_binders(type_, 3)? else {
            return Ok(false);
        };
        let pointer = matches!(
            self.converting().known_applied(types[1])?,
            Some((Known::Former { memory: Some(luminus_terms::Memory::Pointer), .. }, ref given))
                if given.len() == 1 && self.same(given[0], own[0])?
        );
        Ok(pointer
            && self
                .converting()
                .settled_head(types[0])?
                .sort_parts()
                .is_some()
            && self.converting().known_head(types[2])? == Some(Known::Part)
            && matches!(
                self.converting().settled_head(result)?.sort_parts(),
                Some((Some(Class::Tracked), _))
            ))
    }

    /// What a region reads by a role: a declared function that runs, or
    /// is tracked for an observation. One on a sequential cell takes an
    /// address at its binder `at`.
    fn is_instruction(&mut self, global: Global, instruction: Instruction) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some(closure) = self.converting().settled_head(type_)?.function_type() else {
            return Ok(false);
        };
        let node = self.machine.region()[closure];
        // An observation is no instruction: a tracked function.
        let kind = match instruction {
            Instruction::Observation => luminus_terms::Kind::Tracked,
            Instruction::Atomic | Instruction::Sequential { .. } | Instruction::Resolution => {
                luminus_terms::Kind::Runs
            }
        };
        if self.converting().kind_read(node)? != kind {
            return Ok(false);
        }
        let mut telescope = self.converting().telescope_of(closure)?;
        let mut address = false;
        while telescope.given() < telescope.count() {
            let position = telescope.given();
            let type_ = self.converting().parameter(&telescope)?;
            match instruction {
                Instruction::Sequential { at } if position == u32::from(at) => {
                    address = matches!(
                        self.converting().known_applied(type_)?,
                        Some((
                            Known::Former {
                                table: Some(Table::Address),
                                ..
                            },
                            _
                        ))
                    );
                }
                Instruction::Atomic
                | Instruction::Sequential { .. }
                | Instruction::Observation
                | Instruction::Resolution => {}
            }
            self.converting().bind(&mut telescope)?;
        }
        Ok(match instruction {
            Instruction::Sequential { .. } => address,
            Instruction::Atomic | Instruction::Observation | Instruction::Resolution => true,
        })
    }

    /// `waited`: a declared `tracked` function whose first binder is a
    /// `List`, the signals, and whose result is the former `obligations`
    /// applied, which the type of one of its binders is too.
    fn is_waited(&mut self, global: Global, obligations: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some(closure) = self.converting().settled_head(type_)?.function_type() else {
            return Ok(false);
        };
        let node = self.machine.region()[closure];
        if self.converting().kind_read(node)? != luminus_terms::Kind::Tracked {
            return Ok(false);
        }
        let mut telescope = self.converting().telescope_of(closure)?;
        let mut given = false;
        while telescope.given() < telescope.count() {
            let type_ = self.converting().parameter(&telescope)?;
            if telescope.given() == 0
                && !matches!(
                    self.converting().known_applied(type_)?,
                    Some((Known::List, _))
                )
            {
                return Ok(false);
            }
            given |= self.is_applied(type_, obligations)?;
            self.converting().bind(&mut telescope)?;
        }
        let result = self.converting().result(&telescope)?;
        Ok(given && self.is_applied(result, obligations)?)
    }

    /// `progressed`: a declared `tracked` function whose first binder is a
    /// `List`, the trace at the head of a turn, and whose result is the
    /// known `Effects` applied. The rest of its type the checker checks
    /// where the role is declared. O(its binders).
    fn is_progressed(&mut self, global: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some(closure) = self.converting().settled_head(type_)?.function_type() else {
            return Ok(false);
        };
        let node = self.machine.region()[closure];
        if self.converting().kind_read(node)? != luminus_terms::Kind::Tracked {
            return Ok(false);
        }
        let mut telescope = self.converting().telescope_of(closure)?;
        if telescope.given() == telescope.count() {
            return Ok(false);
        }
        let first = self.converting().parameter(&telescope)?;
        if !matches!(
            self.converting().known_applied(first)?,
            Some((Known::List, _))
        ) {
            return Ok(false);
        }
        while telescope.given() < telescope.count() {
            self.converting().bind(&mut telescope)?;
        }
        let result = self.converting().result(&telescope)?;
        Ok(matches!(
            self.converting().known_applied(result)?,
            Some((Known::Effects, ref given)) if given.len() == 1
        ))
    }

    /// Whether a type is the former `former` applied, at its weak head.
    fn is_applied(&mut self, type_: Value, former: Global) -> Rule<bool> {
        Ok(
            match self
                .converting()
                .settled_head(type_)?
                .member_applied(self.machine.region())
            {
                Some(node) => self.machine.same_global(node.global(), former),
                None => false,
            },
        )
    }

    /// A declared former of a `sign` and a `width`.
    fn is_fixed_integer(&mut self, global: Global, sign: Global, width: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, _, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        Ok(self.is_bare(types[0], sign)?
            && self.is_bare(types[1], width)?
            && self
                .converting()
                .settled_head(result)?
                .sort_parts()
                .is_some())
    }

    /// `Effects(done)`: a member, a `type` or one declared, whose type is a
    /// function of one binder, a `List` of `Event`, to a sort, as the rule
    /// of `main` reads its argument (`main_type.rs`).
    fn is_effects(&mut self, global: Global) -> Rule<bool> {
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, _, result)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        if self
            .converting()
            .settled_head(result)?
            .sort_parts()
            .is_none()
        {
            return Ok(false);
        }
        let Some((Known::List, item)) = self.converting().known_applied(types[0])? else {
            return Ok(false);
        };
        Ok(match item[..] {
            [item] => {
                matches!(self.converting().known_applied(item)?, Some((Known::Event, ref none)) if none.is_empty())
            }
            _ => false,
        })
    }

    /// A `type` of `parameters` parameters: what the rule of `main`
    /// reads of `Effects`, `Event`, `Exited` and `Result`, each applied
    /// to its parameters and compared (`main.rs`).
    fn is_former_of(&mut self, global: Global, parameters: u32) -> Rule<bool> {
        Ok(matches!(self.former_type(global)?, Some((_, count)) if count == parameters))
    }

    fn former_type(&mut self, global: Global) -> Rule<Option<(Value, u32)>> {
        let Some((_, parameters, _)) = self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::former)
        else {
            return Ok(None);
        };
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        Ok(Some((type_, parameters)))
    }

    fn is_proposition_sort(&mut self, type_: Value) -> Rule<bool> {
        Ok(matches!(
            self.converting().settled_head(type_)?.sort_parts(),
            Some((Some(Class::Proposition), _))
        ))
    }

    fn is_bare_sort(&mut self, type_: Value) -> Rule<bool> {
        Ok(matches!(
            self.converting().settled_head(type_)?.sort_parts(),
            Some((None, _))
        ))
    }

    fn constructor_types(&mut self, former: Global) -> Rule<Vec<Value>> {
        let mut types = Vec::new();
        for constructor in self.machine.constructor_globals(&self.writer, former) {
            types.push(self.machine.type_by_rule(&self.writer, constructor)?);
        }
        Ok(types)
    }

    fn is_unit(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 0)) = self.former_type(global)? else {
            return Ok(false);
        };
        if !self.is_proposition_sort(type_)? {
            return Ok(false);
        }
        let [constructor] = self.constructor_types(global)?[..] else {
            return Ok(false);
        };
        Ok(self
            .converting()
            .settled_head(constructor)?
            .member_applied(self.machine.region())
            .is_some())
    }

    fn is_empty(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 0)) = self.former_type(global)? else {
            return Ok(false);
        };
        Ok(self.is_proposition_sort(type_)? && self.constructor_types(global)?.is_empty())
    }

    /// A definition of three binders whose result is a sort of
    /// propositions and whose body, at the three, is `equal` at them:
    /// so a proof of it is a proof that its last two arguments are
    /// equal, which is what a rule of computation reads
    /// (`rules_of_computation.rs`).
    fn is_computes(&mut self, global: Global, equal: Global) -> Rule<bool> {
        let Some((_, body)) = self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::definition)
        else {
            return Ok(false);
        };
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((_, variables, result)) = self.opened_binders(type_, 3)? else {
            return Ok(false);
        };
        if !self.is_proposition_sort(result)? {
            return Ok(false);
        }
        let function = self.evaluate(body, crate::value::Environment::EMPTY)?;
        if self
            .converting()
            .settled_head(function)?
            .function()
            .is_none()
        {
            return Ok(false);
        }
        let given = self.state_mut().values().reserve(variables.len());
        for (position, variable) in variables.iter().enumerate() {
            self.state_mut()
                .values()
                .give(given, position as u32, *variable);
        }
        let at = self.machine.applied(&self.writer, function, given)?;
        self.is_at(at, equal, &variables)
    }

    /// `(P: Type) -> Type`, a definition whose body is its binder.
    fn is_gives(&mut self, global: Global) -> Rule<bool> {
        let Some((_, body)) = self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::definition)
        else {
            return Ok(false);
        };
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((binders, variables, result)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        if self
            .converting()
            .settled_head(binders[0])?
            .sort_parts()
            .is_none()
            || self
                .converting()
                .settled_head(result)?
                .sort_parts()
                .is_none()
        {
            return Ok(false);
        }
        let function = self.evaluate(body, crate::value::Environment::EMPTY)?;
        if self
            .converting()
            .settled_head(function)?
            .function()
            .is_none()
        {
            return Ok(false);
        }
        let given = self.state_mut().values().reserve(1);
        self.state_mut().values().give(given, 0, variables[0]);
        let at = self.machine.applied(&self.writer, function, given)?;
        Ok(self.same(at, variables[0])?)
    }

    /// Opens a function type of exactly `count` binders, answering the
    /// type of each binder under the variables before it, the variables,
    /// and the result. None where the type is no such function type.
    #[expect(
        clippy::type_complexity,
        reason = "the parts of a shape, read in place"
    )]
    fn opened_binders(
        &mut self,
        type_: Value,
        count: u32,
    ) -> Rule<Option<(Vec<Value>, Vec<Value>, Value)>> {
        if self
            .converting()
            .settled_head(type_)?
            .function_type()
            .is_none()
        {
            return Ok(None);
        }
        let mut telescope = self.converting().telescope(type_)?;
        if telescope.count() != count {
            return Ok(None);
        }
        let (mut types, mut variables) = (Vec::new(), Vec::new());
        for _ in 0..count {
            types.push(self.converting().parameter(&telescope)?);
            variables.push(Value::from(self.converting().bind(&mut telescope)?));
        }
        let result = self.converting().result(&telescope)?;
        Ok(Some((types, variables, result)))
    }

    fn same(&mut self, left: Value, right: Value) -> Result<bool, Wrong> {
        self.converting().converts_as_it_stands(left, right)
    }

    /// Whether a type is `former` at exactly these arguments.
    fn is_at(&mut self, type_: Value, former: Global, arguments: &[Value]) -> Rule<bool> {
        let Some(rigid) = self
            .converting()
            .settled_head(type_)?
            .member_applied(self.machine.region())
        else {
            return Ok(false);
        };
        let given = rigid.given();
        if !self.machine.same_global(rigid.global(), former)
            || given.count() as usize != arguments.len()
        {
            return Ok(false);
        }
        for (position, argument) in arguments.iter().enumerate() {
            let found = self.machine.region().argument(given, position as u32);
            if !self.same(found.ok_or(Wrong::malformed())?, *argument)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `(T: Type, left: T, right: T) -> proposition Type` with two
    /// parameters, and one constructor at `(T, left, left)`.
    fn is_equal(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 2)) = self.former_type(global)? else {
            return Ok(false);
        };
        let Some((types, variables, result)) = self.opened_binders(type_, 3)? else {
            return Ok(false);
        };
        if !(self.is_bare_sort(types[0])?
            && self.same(types[1], variables[0])?
            && self.same(types[2], variables[0])?
            && self.is_proposition_sort(result)?)
        {
            return Ok(false);
        }
        let [constructor] = self.constructor_types(global)?[..] else {
            return Ok(false);
        };
        let Some((_, own, result)) = self.opened_binders(constructor, 2)? else {
            return Ok(false);
        };
        self.is_at(result, global, &[own[0], own[1], own[1]])
    }

    /// Whether a type is `function (a: T, b: T) -> proposition Type`.
    fn is_relation(&mut self, type_: Value, of: Value) -> Rule<bool> {
        let Some((types, _, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        Ok(self.same(types[0], of)?
            && self.same(types[1], of)?
            && self.is_proposition_sort(result)?)
    }

    /// `(T: Type, Related: relation on T, objective: _, a: T, b: T) ->
    /// proposition Type` with three parameters, and the four constructors
    /// of the least equivalence: a step of `Related`, the same value, a
    /// step back, and two steps through a value.
    fn is_equivalent(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 3)) = self.former_type(global)? else {
            return Ok(false);
        };
        let Some((types, variables, result)) = self.opened_binders(type_, 5)? else {
            return Ok(false);
        };
        if !(self.is_bare_sort(types[0])?
            && self.is_relation(types[1], variables[0])?
            && self.same(types[3], variables[0])?
            && self.same(types[4], variables[0])?
            && self.is_proposition_sort(result)?)
        {
            return Ok(false);
        }
        let [step, same, back, through] = self.constructor_types(global)?[..] else {
            return Ok(false);
        };
        // Each constructor: how many fields of `T` come first, then the
        // pairs each proof field is at, then the pair of the result. A
        // proof field of the first constructor is of `Related`, and of
        // the others of the type itself.
        #[expect(
            clippy::type_complexity,
            reason = "the parts of a shape, read in place"
        )]
        let shapes: [(Value, u32, &[(usize, usize)], (usize, usize), bool); 4] = [
            (step, 2, &[(0, 1)], (0, 1), true),
            (same, 1, &[], (0, 0), false),
            (back, 2, &[(1, 0)], (0, 1), false),
            (through, 3, &[(0, 1), (1, 2)], (0, 2), false),
        ];
        for (constructor, values, proofs, at, related) in shapes {
            let count = 3 + values + proofs.len() as u32;
            let Some((types, own, result)) = self.opened_binders(constructor, count)? else {
                return Ok(false);
            };
            let parameters = [own[0], own[1], own[2]];
            let field = |position: usize| own[3 + position];
            for value in 0..values as usize {
                if !self.same(types[3 + value], own[0])? {
                    return Ok(false);
                }
            }
            for (proof, &(left, right)) in proofs.iter().enumerate() {
                let type_ = types[3 + values as usize + proof];
                let holds = if related {
                    let given = self.state_mut().values().reserve(2);
                    self.state_mut().values().give(given, 0, field(left));
                    self.state_mut().values().give(given, 1, field(right));
                    let applied = self.machine.applied(&self.writer, own[1], given)?;
                    self.same(type_, applied)?
                } else {
                    let arguments = [
                        parameters[0],
                        parameters[1],
                        parameters[2],
                        field(left),
                        field(right),
                    ];
                    self.is_at(type_, global, &arguments)?
                };
                if !holds {
                    return Ok(false);
                }
            }
            let arguments = [
                parameters[0],
                parameters[1],
                parameters[2],
                field(at.0),
                field(at.1),
            ];
            if !self.is_at(result, global, &arguments)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `(T: Type, Related: relation on T, objective: _) -> Type` with
    /// three parameters and one constructor of one field of `T`, whose
    /// `objective` is of the type `equivalent` asks.
    fn is_quotient(&mut self, global: Global, equivalent: Global) -> Rule<bool> {
        let Some((type_, 3)) = self.former_type(global)? else {
            return Ok(false);
        };
        let Some((types, variables, result)) = self.opened_binders(type_, 3)? else {
            return Ok(false);
        };
        if !(self.is_bare_sort(types[0])?
            && self.is_relation(types[1], variables[0])?
            && self
                .converting()
                .settled_head(result)?
                .sort_parts()
                .is_some())
        {
            return Ok(false);
        }
        // The `objective` of the two formers is of one type, since a row
        // of `Equal` hands the one to the other.
        let of_equivalent = self.machine.type_by_rule(&self.writer, equivalent)?;
        let mut telescope = self.converting().telescope(of_equivalent)?;
        self.converting().give(&mut telescope, variables[0])?;
        self.converting().give(&mut telescope, variables[1])?;
        let asked = self.converting().parameter(&telescope)?;
        if !self.same(types[2], asked)? {
            return Ok(false);
        }
        let [constructor] = self.constructor_types(global)?[..] else {
            return Ok(false);
        };
        let Some((types, own, result)) = self.opened_binders(constructor, 4)? else {
            return Ok(false);
        };
        Ok(
            self.same(types[3], own[0])?
                && self.is_at(result, global, &[own[0], own[1], own[2]])?,
        )
    }

    /// Whether a declared former has the shape its role in a record in a
    /// cell reads (`luminus_rules_typing`, `cells.rs`): `Pointer` of one type; `Access` of a type,
    /// an address of it, a content of it and a part, to the `tracked`
    /// sort; `Shell` of those, two more and the family it was cut from
    /// (`is_family_type`). O(the binders).
    fn is_memory_former(&mut self, global: Global, memory: Option<Memory>) -> Rule<bool> {
        let count = match memory {
            None => return Ok(true),
            Some(Memory::Pointer) => 1,
            Some(Memory::Access) => 4,
            Some(Memory::Shell) => 7,
        };
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, own, result)) = self.opened_binders(type_, count)? else {
            return Ok(false);
        };
        if self
            .converting()
            .settled_head(types[0])?
            .sort_parts()
            .is_none()
        {
            return Ok(false);
        }
        if memory == Some(Memory::Pointer) {
            return Ok(true);
        }
        let at = matches!(
            self.converting().known_applied(types[1])?,
            Some((Known::Former { memory: Some(Memory::Pointer), .. }, ref given))
                if given.len() == 1 && self.same(given[0], own[0])?
        );
        let content = matches!(
            self.converting().known_applied(types[2])?,
            Some((Known::Content, ref given)) if given.len() == 1 && self.same(given[0], own[0])?
        );
        let family = match memory {
            Some(Memory::Shell) => self.is_family_type(types[6])?,
            _ => true,
        };
        Ok(at
            && content
            && family
            && self.converting().known_head(types[3])? == Some(Known::Part)
            && matches!(
                self.converting().settled_head(result)?.sort_parts(),
                Some((Some(luminus_terms::Class::Tracked), _))
            ))
    }

    /// Whether a member is a declared former that gives a sort, of the
    /// shape its row of the backend's table reads. O(the binders).
    fn is_table_former(&mut self, global: Global, table: Option<Table>) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let mut type_ = self.machine.type_by_rule(&self.writer, global)?;
        let mut binders = Vec::new();
        if self
            .converting()
            .settled_head(type_)?
            .function_type()
            .is_some()
        {
            let mut telescope = self.converting().telescope(type_)?;
            binders.extend(
                self.open_binders(&mut telescope)?
                    .into_iter()
                    .map(|(type_, _)| type_),
            );
            type_ = self.converting().result(&telescope)?;
        }
        if self
            .converting()
            .settled_head(type_)?
            .sort_parts()
            .is_none()
        {
            return Ok(false);
        }
        match table {
            Some(table) => self.is_in_table(global, table, &binders),
            None => Ok(true),
        }
    }

    /// Whether a member is a declared function of a type and a value of
    /// it to `natural`. O(1).
    fn is_nodes(&mut self, global: Global, natural: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, variables, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        if self
            .converting()
            .settled_head(types[0])?
            .sort_parts()
            .is_none()
            || !self.same(types[1], variables[0])?
        {
            return Ok(false);
        }
        Ok(
            match self
                .converting()
                .settled_head(result)?
                .member_applied(self.machine.region())
            {
                Some(node) => {
                    node.arguments().is_none() && self.machine.same_global(node.global(), natural)
                }
                None => false,
            },
        )
    }

    /// Whether a member is a declared function of one type to `natural`.
    /// O(1).
    fn is_depth(&mut self, global: Global, natural: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, _, result)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        if self
            .converting()
            .settled_head(types[0])?
            .sort_parts()
            .is_none()
        {
            return Ok(false);
        }
        Ok(
            match self
                .converting()
                .settled_head(result)?
                .member_applied(self.machine.region())
            {
                Some(node) => {
                    node.arguments().is_none() && self.machine.same_global(node.global(), natural)
                }
                None => false,
            },
        )
    }

    /// Whether a member is the former of a judgment read off a type: of
    /// one type to a sort, declared, or for `NoSize` and `Plain` defined.
    /// What the definition states is what the judgment is trusted to
    /// prove (`model/README.md`). O(1).
    fn reads_a_property(&mut self, global: Global, judgment: Judgment) -> Rule<bool> {
        // `NoSize` and `Plain` are definitions the judgment proves, read by
        // their bodies where nothing asks the judgment; the others are
        // names that only the judgment proves.
        let defined = matches!(judgment, Judgment::NoSize | Judgment::Plain);
        let external = self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some();
        if judgment == Judgment::Depth || external == defined {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, _, result)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        Ok(self
            .converting()
            .settled_head(types[0])?
            .sort_parts()
            .is_some()
            && self
                .converting()
                .settled_head(result)?
                .sort_parts()
                .is_some())
    }

    /// Whether the binders of a declared former are those its row of the
    /// backend's table reads: none for a byte, a type for an address and
    /// for `Unaligned`, a type and a `Natural` for an array, a precision
    /// of two constructors of no field for a float, and for a vector a
    /// `Sign`, a `Width` and the lanes, of the type `count` reads.
    fn is_in_table(&mut self, former: Global, table: Table, binders: &[Value]) -> Rule<bool> {
        Ok(match (table, binders) {
            (Table::Byte, []) => true,
            (Table::Address | Table::Unaligned, [of]) => {
                self.converting().settled_head(*of)?.sort_parts().is_some()
            }
            (Table::Array, [of, count]) => {
                self.converting().settled_head(*of)?.sort_parts().is_some()
                    && self.converting().known_head(*count)? == Some(Known::Natural)
            }
            (Table::Float, [precision]) => match self
                .converting()
                .settled_head(*precision)?
                .member_applied(self.machine.region())
            {
                Some(rigid) => {
                    let former = rigid.global();
                    self.has_fields(former, &[0, 0])?
                }
                None => false,
            },
            (Table::Vector { count }, [sign, width, lanes]) => {
                let count = self.converting().companion(former, count)?;
                self.converting().known_head(*sign)? == Some(Known::Sign)
                    && self.converting().known_head(*width)? == Some(Known::Width)
                    && self.is_lane_count(count, *lanes)?
            }
            _ => false,
        })
    }

    /// Whether a member is a definition of one binder of the type `lanes`
    /// to a `Natural`: the count of the lanes of a vector, which the
    /// layout reads by computing it, so no place of a constructor means
    /// a count. O(1).
    fn is_lane_count(&mut self, count: Global, lanes: Value) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, count)
            .and_then(Declaration::definition)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, count)?;
        let Some((types, _, result)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        Ok(self.same(types[0], lanes)?
            && self.converting().known_head(result)? == Some(Known::Natural))
    }

    /// `lane`: a declared function whose last two binders are a vector and
    /// a `Natural`, to a `Natural`. O(the binders).
    fn is_lane(&mut self, global: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        if self
            .converting()
            .settled_head(type_)?
            .function_type()
            .is_none()
        {
            return Ok(false);
        }
        let mut telescope = self.converting().telescope(type_)?;
        let mut types = Vec::new();
        types.extend(
            self.open_binders(&mut telescope)?
                .into_iter()
                .map(|(type_, _)| type_),
        );
        let result = self.converting().result(&telescope)?;
        let [.., vector, index] = types[..] else {
            return Ok(false);
        };
        Ok(self.is_vector_type(vector)?
            && self.converting().known_head(index)? == Some(Known::Natural)
            && self.converting().known_head(result)? == Some(Known::Natural))
    }

    /// What a vector literal is written with: a declared function whose
    /// result is a tuple whose first field is a vector. O(the binders).
    fn is_vector_literal(&mut self, global: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        if self
            .converting()
            .settled_head(type_)?
            .function_type()
            .is_none()
        {
            return Ok(false);
        }
        let mut telescope = self.converting().telescope(type_)?;
        self.open_binders(&mut telescope)?;
        let result = self.converting().result(&telescope)?;
        let Some(closure) = self.converting().settled_head(result)?.tuple_type() else {
            return Ok(false);
        };
        let fields = self.converting().telescope_of(closure)?;
        if fields.count() == 0 {
            return Ok(false);
        }
        let first = self.converting().parameter(&fields)?;
        self.is_vector_type(first)
    }

    /// Whether a type is `Vector(sign, width, lanes)` of a former the
    /// table lays out as a vector.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn is_vector_type(&mut self, type_: Value) -> Rule<bool> {
        Ok(matches!(
            self.converting().known_head(type_)?,
            Some(Known::Former {
                table: Some(Table::Vector { .. }),
                ..
            })
        ))
    }

    /// `rep`: a declared function of a type and a value of it. What it
    /// gives is checked where it is given: each word is compared with
    /// the type `rep` states (`rep.rs`).
    fn is_rep(&mut self, global: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, variables, _)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        Ok(self
            .converting()
            .settled_head(types[0])?
            .sort_parts()
            .is_some()
            && self.same(types[1], variables[0])?)
    }

    /// A word of `rep`: a definition of the binders its kind is given,
    /// the type and the cells of an array, the sign, the width and an
    /// integer, or the type and an address. Its result is compared with
    /// the type `rep` states where it is given (`rep.rs`).
    fn is_rep_word(&mut self, global: Global, word: luminus_terms::RepWord) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::definition)
            .is_some()
        {
            return Ok(false);
        }
        let count = match word {
            luminus_terms::RepWord::Integer => 3,
            luminus_terms::RepWord::Cells | luminus_terms::RepWord::Address => 2,
        };
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        Ok(self.opened_binders(type_, count)?.is_some())
    }

    /// `layout`: a declared function of one type to `Layout`, a `type` of
    /// no binder whose constructors hold, in order, what
    /// `language/memory.md` says (`layout.rs`), with a kind of scalar of
    /// four constructors, the first holding a flag of two of no field.
    fn is_layout(&mut self, global: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, _, result)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        if self
            .converting()
            .settled_head(types[0])?
            .sort_parts()
            .is_none()
        {
            return Ok(false);
        }
        let Some(layout) = self
            .converting()
            .settled_head(result)?
            .member_applied(self.machine.region())
        else {
            return Ok(false);
        };
        if layout.arguments().is_some() {
            return Ok(false);
        }
        let layout = layout.global();
        let shapes = LayoutNode::<Value>::SHAPES;
        let Some((_, 0)) = self.former_type(layout)? else {
            return Ok(false);
        };
        let constructors = self.constructor_types(layout)?;
        if constructors.len() != shapes.len() {
            return Ok(false);
        }
        for (constructor, shape) in constructors.into_iter().zip(shapes) {
            if shape.is_empty() {
                if !self.is_bare(constructor, layout)? {
                    return Ok(false);
                }
                continue;
            }
            let Some((fields, _, result)) = self.opened_binders(constructor, shape.len() as u32)?
            else {
                return Ok(false);
            };
            if !self.is_bare(result, layout)? {
                return Ok(false);
            }
            for (field, kind) in fields.into_iter().zip(shape.iter()) {
                let holds = match kind {
                    LayoutField::Itself => self.is_bare(field, layout)?,
                    LayoutField::Number => {
                        self.converting().known_head(field)? == Some(Known::Natural)
                    }
                    LayoutField::Scalar => self.is_scalar_kind(field)?,
                };
                if !holds {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// The kind of a scalar: a `type` of no binder and four constructors,
    /// a number by a flag of two constructors of no field, a byte, an
    /// address and code.
    fn is_scalar_kind(&mut self, type_: Value) -> Rule<bool> {
        let Some(node) = self
            .converting()
            .settled_head(type_)?
            .member_applied(self.machine.region())
        else {
            return Ok(false);
        };
        if node.arguments().is_some() {
            return Ok(false);
        }
        let kind = node.global();
        let counts: Vec<u32> = ScalarKind::<Value>::SHAPES
            .iter()
            .map(|shape| shape.len() as u32)
            .collect();
        if !self.has_fields(kind, &counts)? {
            return Ok(false);
        }
        let types = self.constructor_types(kind)?;
        let Some(&number) = ScalarKind::Number { signed: () }.number().item(&types) else {
            return Ok(false);
        };
        let Some((fields, _, _)) = self.opened_binders(number, 1)? else {
            return Ok(false);
        };
        match self
            .converting()
            .settled_head(fields[0])?
            .member_applied(self.machine.region())
        {
            Some(flag) => {
                Ok(flag.arguments().is_none() && self.has_fields(flag.global(), &[0, 0])?)
            }
            None => Ok(false),
        }
    }

    /// Whether a `type` of no binder has one constructor for each count
    /// given, each of as many fields, its result the type alone.
    fn has_fields(&mut self, former: Global, fields: &[u32]) -> Rule<bool> {
        let Some((_, 0)) = self.former_type(former)? else {
            return Ok(false);
        };
        let constructors = self.constructor_types(former)?;
        if constructors.len() != fields.len() {
            return Ok(false);
        }
        for (constructor, &fields) in constructors.into_iter().zip(fields) {
            let result = if fields == 0 {
                constructor
            } else {
                match self.opened_binders(constructor, fields)? {
                    Some((_, _, result)) => result,
                    None => return Ok(false),
                }
            };
            if !self.is_bare(result, former)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether a type is `Float(precision)` of a former the table lays
    /// out as a float.
    fn is_float_type(&mut self, type_: Value) -> Rule<bool> {
        Ok(matches!(
            self.converting().known_head(type_)?,
            Some(Known::Former {
                table: Some(Table::Float),
                ..
            })
        ))
    }

    /// `from_bits`: a declared function of a precision and an integer
    /// type to a tuple of a float and a proof.
    fn is_from_bits(&mut self, global: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, _, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        if !matches!(
            self.converting().known_head(types[1])?,
            Some(Known::FixedInteger { .. })
        ) {
            return Ok(false);
        }
        let Some(closure) = self.converting().settled_head(result)?.tuple_type() else {
            return Ok(false);
        };
        let telescope = self.converting().telescope_of(closure)?;
        if telescope.count() != 2 {
            return Ok(false);
        }
        let float = self.converting().parameter(&telescope)?;
        self.is_float_type(float)
    }

    /// `bits_of`: a declared function of a precision and a float to the
    /// `Natural`.
    fn is_bits_of(&mut self, global: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, _, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        Ok(self.is_float_type(types[1])?
            && self.converting().known_head(result)? == Some(Known::Natural))
    }

    /// An allocator: a declared function whose result is a tuple whose
    /// last field is of a `type` of no binder but one, of two
    /// constructors, the first of no field and the second of one.
    /// Whether a member has the shape of a static address: a declared
    /// function that runs, of at least one binder, each a key or chosen
    /// at compile time, so its value is fixed when the program is built.
    /// O(the binders).
    fn is_static_address(&mut self, global: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some(closure) = self.converting().settled_head(type_)?.function_type() else {
            return Ok(false);
        };
        let node = self.machine.region()[closure];
        if self.converting().kind_read(node)? != luminus_terms::Kind::Runs {
            return Ok(false);
        }
        let mut telescope = self.converting().telescope_of(closure)?;
        if telescope.count() == 0 {
            return Ok(false);
        }
        while telescope.given() < telescope.count() {
            let key = self.converting().next_binder(&telescope)?.constant;
            let type_ = self.converting().parameter(&telescope)?;
            if !key && !self.converting().chosen_at_compile_time(type_)? {
                return Ok(false);
            }
            self.converting().bind(&mut telescope)?;
        }
        Ok(true)
    }

    /// Whether a member stated to make an address at a constant offset
    /// from another, or one seen at another type, is a declared function
    /// of `binders` binders whose result is a `Pointer`: the step of an
    /// address reads its arguments by their places (`cells.rs`,
    /// `address_step`).
    fn is_address_at_offset(&mut self, global: Global, binders: u32) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        if self
            .converting()
            .settled_head(type_)?
            .function_type()
            .is_none()
        {
            return Ok(false);
        }
        let mut telescope = self.converting().telescope(type_)?;
        if telescope.count() != binders {
            return Ok(false);
        }
        self.open_binders(&mut telescope)?;
        let result = self.converting().result(&telescope)?;
        Ok(matches!(
            self.converting().known_head(result)?,
            Some(Known::Former {
                memory: Some(luminus_terms::Memory::Pointer),
                ..
            })
        ))
    }

    /// Whether a member stated `with_address` is a declared function of
    /// the binders the allocation reads by place, whose binder there is a
    /// `Pointer` and whose result is a tuple of the address it gives first,
    /// a `Pointer` (`luminus_rules_conversion`, `addresses.rs`, `moved_from`).
    fn is_address_moved(&mut self, global: Global) -> Rule<bool> {
        use luminus_rules_conversion::addresses::{
            WITH_ADDRESS_ADDRESS, WITH_ADDRESS_BINDERS, WITH_ADDRESS_TO,
        };
        if self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_none()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        if self
            .converting()
            .settled_head(type_)?
            .function_type()
            .is_none()
        {
            return Ok(false);
        }
        let mut telescope = self.converting().telescope(type_)?;
        if telescope.count() != WITH_ADDRESS_BINDERS {
            return Ok(false);
        }
        let mut moved = false;
        while telescope.given() < telescope.count() {
            if telescope.given() == WITH_ADDRESS_ADDRESS {
                let parameter = self.converting().parameter(&telescope)?;
                moved = self.is_pointer(parameter)?;
            }
            self.converting().bind(&mut telescope)?;
        }
        let result = self.converting().result(&telescope)?;
        let Some(fields) = self.converting().settled_head(result)?.tuple_type() else {
            return Ok(false);
        };
        let mut fields = self.converting().telescope_of(fields)?;
        let gives_to = fields.count() > WITH_ADDRESS_TO;
        if !moved || !gives_to {
            return Ok(false);
        }
        while fields.given() != WITH_ADDRESS_TO {
            self.converting().bind(&mut fields)?;
        }
        let to = self.converting().parameter(&fields)?;
        self.is_pointer(to)
    }

    /// Whether a type is the known `Pointer` at its head.
    fn is_pointer(&mut self, type_: Value) -> Rule<bool> {
        Ok(matches!(
            self.converting().known_head(type_)?,
            Some(Known::Former {
                memory: Some(luminus_terms::Memory::Pointer),
                ..
            })
        ))
    }

    /// Whether a member stated `outer` is a declared function of a type
    /// `F`, two `Pointer(F)` and one more binder, to a `Pointer(F)`.
    fn is_outer(&mut self, global: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, variables, result)) = self.opened_binders(type_, 4)? else {
            return Ok(false);
        };
        let pointer = |check: &mut Self, type_| -> Rule<bool> {
            let Some(node) = check
                .converting()
                .settled_head(type_)?
                .member_applied(check.machine.region())
            else {
                return Ok(false);
            };
            let Some(arguments) = node.arguments().filter(|arguments| arguments.count() == 1)
            else {
                return Ok(false);
            };
            let pointed = check
                .machine
                .region()
                .argument(arguments, 0)
                .ok_or(Wrong::malformed())?;
            Ok(matches!(
                check.converting().known_name(node.global()),
                Some(Known::Former {
                    memory: Some(luminus_terms::Memory::Pointer),
                    ..
                })
            ) && check.same(pointed, variables[0])?)
        };
        Ok(pointer(self, types[1])? && pointer(self, types[2])? && pointer(self, result)?)
    }

    /// Whether a member stated `pack` (`packs`) or `unpack` of the former
    /// `unaligned` is a declared function of a type `T` and a value of
    /// `T` to `Unaligned(T)`, or of `Unaligned(T)` to `T`.
    fn is_packing(&mut self, global: Global, unaligned: Global, packs: bool) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let type_ = self.machine.type_by_rule(&self.writer, global)?;
        let Some((types, variables, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        let (plain, aligned_one) = if packs {
            (types[1], result)
        } else {
            (result, types[1])
        };
        let Some(node) = self
            .converting()
            .settled_head(aligned_one)?
            .member_applied(self.machine.region())
        else {
            return Ok(false);
        };
        let Some(arguments) = node.arguments().filter(|arguments| arguments.count() == 1) else {
            return Ok(false);
        };
        let of = self
            .machine
            .region()
            .argument(arguments, 0)
            .ok_or(Wrong::malformed())?;
        Ok(self.machine.same_global(node.global(), unaligned)
            && self.same(of, variables[0])?
            && self.same(plain, variables[0])?)
    }

    fn is_allocator(&mut self, global: Global) -> Rule<bool> {
        if !self
            .machine
            .declaration(&self.writer, global)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        let mut type_ = self.machine.type_by_rule(&self.writer, global)?;
        if self
            .converting()
            .settled_head(type_)?
            .function_type()
            .is_some()
        {
            let mut telescope = self.converting().telescope(type_)?;
            self.open_binders(&mut telescope)?;
            type_ = self.converting().result(&telescope)?;
        }
        let Some(closure) = self.converting().settled_head(type_)?.tuple_type() else {
            return Ok(false);
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        if telescope.count() == 0 {
            return Ok(false);
        }
        while telescope.given() + 1 < telescope.count() {
            self.converting().bind(&mut telescope)?;
        }
        let made = self.converting().parameter(&telescope)?;
        let Some(rigid) = self
            .converting()
            .settled_head(made)?
            .member_applied(self.machine.region())
        else {
            return Ok(false);
        };
        let former = rigid.global();
        let Some((_, 1)) = self.former_type(former)? else {
            return Ok(false);
        };
        // Read as an `Option`, through its table.
        let constructors = self.constructor_types(former)?;
        if constructors.len() != OptionForm::NAMES.len() {
            return Ok(false);
        }
        let (Some(&none), Some(&some)) = (
            OptionForm::None.number().item(&constructors),
            OptionForm::Some.number().item(&constructors),
        ) else {
            return Ok(false);
        };
        // Each constructor is read with the parameter: `None` of it
        // alone, `Some` of it and of one field.
        Ok(self.opened_binders(none, 1)?.is_some() && self.opened_binders(some, 2)?.is_some())
    }
}

/// Whether a former of the table states its cells where it is the
/// `Array`, and only there.
fn cells_stated(table: Option<luminus_terms::Table>, given: bool) -> bool {
    given == (table == Some(luminus_terms::Table::Array))
}

/// Whether a known name states the cells of an array.
fn cells_given(known: Known) -> bool {
    matches!(known, Known::Former { cells: Some(_), .. })
}
