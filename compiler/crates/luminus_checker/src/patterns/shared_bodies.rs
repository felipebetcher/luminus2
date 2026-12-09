//! A row reached on several paths has one body, checked once with its
//! names as variables (`language/syntax.md`, Rows). Before the tree is
//! written it is walked as it will be, writing nothing: at each split the
//! rules say which constructors with rows fit under the refinement of
//! the path (`Check::probe`), so the count of the leaves that are code and
//! take each body is exact (`reach`). A body two or more take is a join
//! point bound in front of the statement in work, whose binders are the
//! names of its row and the values used once around it that it names
//! (`join_row`), then, for each row before its own made only of
//! constructors, the fact that the scrutinee is not that row, which the
//! checker finds (`= _`, `facts`); each leaf that is code calls it, and
//! proves those facts where it stands, from the hypotheses of its path. A
//! body one leaf takes is written at its leaf and keeps the refinement of
//! its path. OCaml counts the uses of a shared action after compiling and
//! inlines one used once (`Simplif.simplify_exits`), which its named
//! variables allow; a term here holds its variables by distance, so the
//! binder is known before the tree is written, and the count is made
//! first. Its or-patterns refine nothing in the body either
//! (`typecore.ml`, `Ppat_or`).
//!
//! Time: the tree walked once more as it will be, writing nothing,
//! O(rows × their tests), and for each body two or more leaves take one
//! fact for each row before its own made only of constructors.

use crate::patterns::rows::{
    Gives, Join, JoinBinders, Kind, Named, Place, Reached, Row, Rows, Stands, Test, opens,
};
use crate::patterns::sides::{has_alternatives, paths_disagree};
use crate::walk::entries::check_against;
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Head, Name, Node, Pattern};
use luminus_checker_asking::heads::Handed;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_report::printer::field_signs;
use luminus_checker_state::checker::{Reading as _, Stop, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::in_front::Writing;
use luminus_checker_tokens::search::motives::empty;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_names::names::Constructor;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ReadsCountKept;
use luminus_rules::TypingReads;
use luminus_rules::terms::ConstructorNumber;
use luminus_rules::{Arm, BinderPart, DefaultPart, Expected, Fresh, Nesting, Typed, Value, Wrong};
use luminus_structures::Map;

impl Rows {
    /// What each body of the rows, and the rest, is reached by, where one
    /// may be reached on several paths: the tree is first walked as it
    /// will be written, asking which constructor fits at each split and
    /// writing nothing (`reach`), so the count of the leaves that take
    /// each is exact. Time: the splits once more, which costs the
    /// patterns.
    pub(super) fn reached_where_shared(
        &mut self,
        check: &mut Walking<'_>,
        rows: &[Row],
    ) -> Stopping<Map<Gives, Reached>> {
        if rows.len() < 2 && !has_alternatives(check, rows) {
            return Ok(Map::default());
        }
        self.reached(check, rows)
    }

    /// The bodies of `reached` that more than one leaf takes, in the order
    /// they are written.
    pub(super) fn taken_twice(reached: Map<Gives, Reached>) -> Vec<(Node, Reached)> {
        let mut shared: Vec<(Node, Reached)> = reached
            .into_iter()
            .filter_map(|(gives, reached)| match gives {
                Gives::Body(body) if reached.live > 1 => Some((body, reached)),
                Gives::Body(_) | Gives::Rest => None,
            })
            .collect();
        shared.sort_by_key(|(body, _)| body.index());
        shared
    }

    /// Binds the join point of each body several leaves take in front of
    /// the statement of `writing`, for the leaves to call.
    pub(super) fn join_rows<'s>(
        &mut self,
        check: &mut Walking<'s>,
        writing: &mut Writing<'s>,
        (rows, shared): (&[Row], Vec<(Node, Reached)>),
        expected: Expected,
    ) -> Stopping<()> {
        // A join point's type is written before its body is walked: where
        // the ends meet and the meeting is not decided, its result is an
        // unknown under its binders that the meeting solves.
        let ends = self.ends(check);
        let meeting = ends
            .and_then(|ends| check.frames.get::<crate::writes::Ends>(ends).meeting())
            .filter(|&meeting| !crate::meetings::decision::is_decided(check, meeting));
        for (body, reached) in shared {
            // The body ends what the `match` ends, walked once in its join
            // point.
            if let Some(ends) = ends {
                crate::writes::hand_on(check, body, ends);
            }
            let facts = self.facts(check, rows, body)?;
            let join = Self::join_row(
                check,
                writing,
                body,
                (&reached.names, &facts),
                (expected, meeting),
            )?;
            self.joins.insert(body, join);
        }
        Ok(())
    }

    /// What a body several leaves take has on each path: that the
    /// scrutinee is none of the rows before its own made only of
    /// constructors (`language/syntax.md`, Rows), each `Not(Equal(
    /// scrutinee, row))`. Each is a binder of its join point that the
    /// checker finds (`= _`), so each leaf that calls it proves it where
    /// it stands, from the hypotheses of its path. None in a file that
    /// knows no `Equal` or `Empty`. O(the rows before it and their
    /// patterns).
    fn facts(&mut self, check: &mut Walking<'_>, rows: &[Row], body: Node) -> Stopping<Vec<Value>> {
        let Some(own) = rows.iter().position(|row| row.gives == Gives::Body(body)) else {
            return Ok(Vec::new());
        };
        for name in [
            luminus_names::role_table::Role::Equal,
            luminus_names::role_table::Role::Empty,
        ] {
            if check.checker.members.offered(name).is_none() {
                return Ok(Vec::new());
            }
        }
        let Place { type_, value, .. } = self.places[0];
        let mut facts = Vec::new();
        for row in &rows[..own] {
            let [
                Test {
                    place: 0, pattern, ..
                },
            ] = row.tests[..]
            else {
                continue;
            };
            let Some(of_row) = pattern_value(&mut check.asking(), pattern, type_)? else {
                continue;
            };
            facts.push(difference(check, self.node, [type_, value, of_row])?);
        }
        Ok(facts)
    }

    /// The join point of a body several leaves take, bound in front of
    /// the statement in work before the tree is written
    /// (`language/syntax.md`, Rows; `luminus_rules`, `join.rs`): its
    /// binders are the names of the row, then the values used once around
    /// it that the body names, and its body is written once, with its
    /// names as variables. Termination reads each binder as the least of
    /// what the leaves give it. Where no sequence stands to take the
    /// statement, no join point is bound and the body is written at each
    /// leaf.
    // tidy(decides write_in_front): the join point of a body several leaves take, which hands in no
    // part
    fn join_row<'s>(
        check: &mut Walking<'s>,
        writing: &mut Writing<'s>,
        body: Node,
        (names, facts): (&[Named], &[Value]),
        (expected, meeting): (Expected, Option<usize>),
    ) -> Stopping<Join> {
        let statement = check.checker.here.statement();
        let texts: Vec<&str> = names
            .iter()
            .map(|(name, _, _)| statement.text(*name))
            .collect();
        // The join's binders: its body is written here against them, so
        // they are read here, where it is bound, and each row that calls
        // it hands them. A request on the path that waits and claims a
        // token handed here is pressed first, so its moves, which stand in
        // front of its statement, are taken before the tokens are read
        // (`meeting.rs`, `pressed_where_claimed`): nothing walked later is
        // placed before this point.
        let mut carried = crate::loops::handed::carried(check, body, &texts)?;
        let places: Vec<(luminus_rules::Local, Vec<u32>)> = carried
            .iter()
            .map(|handed| (handed.origin, Vec::new()))
            .collect();
        if crate::meetings::meeting::pressed_where_claimed(check, &places)? {
            carried = crate::loops::handed::carried(check, body, &texts)?;
        }
        let at = writing.statement.clone();
        let local =
            luminus_checker_tokens::in_front::write_in_front(check, at, (), |check, ()| {
                Self::join_in(
                    check,
                    writing,
                    body,
                    (names, &texts, &carried, facts),
                    (expected, meeting),
                )
            })?;
        Ok(Join {
            local,
            names: texts.iter().map(|text| (*text).to_owned()).collect(),
            carried: carried.iter().map(|handed| handed.origin).collect(),
            gives: expected.type_(),
        })
    }

    fn join_in<'s>(
        check: &mut Walking<'s>,
        writing: &mut Writing<'s>,
        body: Node,
        (names, texts, carried, facts): JoinBinders<'_, 's>,
        (expected, meeting): (Expected, Option<usize>),
    ) -> Stopping<luminus_rules::Local> {
        let kind = check.checker.rules.count_kept().position_here().kind();
        let cells: Vec<Name> = names.iter().map(|&(name, _, _)| name).collect();
        let all: Vec<Option<&'s str>> = texts
            .iter()
            .map(|text| Some(*text))
            .chain(carried.iter().map(|handed| handed.name))
            .collect();
        writing.reserve(&mut check.tokens(), 1);
        let declaring = check.typing().join_begins(Fresh::NEW, None);
        let signature = Self::join_signature(
            check,
            (kind, body),
            (names, carried, facts),
            (expected, true, meeting),
        )?;
        let (binding, awaited) =
            declaring.answer(&mut check.typing(), &mut writing.sequence, signature)?;
        // A join point that carries no value used once carries no token:
        // nothing crosses the ends of the `match`.
        if let Some(meeting) = meeting {
            let join = binding.expected().type_();
            crate::meetings::decided_early::decided_unless_carried(check, body, meeting, join)?;
        }
        check.checker.scope.enter(None, binding.name());
        let level = luminus_checker_asking::heads::WriterLevel::now(&check.asking());
        let rebinding = luminus_checker_asking::heads::Rebinding::standing_for(Self::stood_for(
            check, names, carried,
        )?);
        let function = luminus_checker_asking::function_drivers::function_driven(
            check,
            (binding.expected(), Some(awaited)),
            Some(kind),
            all.len() + facts.len(),
            |check, position| {
                all.get(position)
                    .copied()
                    .flatten()
                    .map(|name| check.checker.rules.name(name))
            },
            |check, position, local, mark| {
                let name = all.get(position).copied().flatten();
                match position
                    .checked_sub(texts.len())
                    .and_then(|at| carried.get(at))
                {
                    Some(handed) => {
                        check
                            .checker
                            .scope
                            .enter_standing_for(name, local, mark, handed.origin);
                    }
                    None => check.checker.scope.enter_marked(name, local, mark),
                }
            },
            // The body reads the binders in place of the locals they stand
            // for, as a loop's does. Each name of the row that has a cell
            // gets it there, as at a leaf (`name_places`).
            |check, _, asked| {
                let ends = crate::writes::ends_at(check, body);
                crate::writes::under_binders(check, (&rebinding, level, 0), |check| {
                    luminus_checker_tokens::in_front::body(check, (asked, ends), |check| {
                        crate::places::place::binder_cells(check, body, &cells)?;
                        Ok(check_against(check, body, asked)?)
                    })
                })
            },
        );
        let function = function?;
        let name = binding.name();
        crate::loops::join_point::join_ended(
            &mut check.asking(),
            &mut writing.sequence,
            binding,
            function,
            Some(&[]),
        )?;
        Ok(name)
    }

    /// The locals the binders of a join point stand for: the place of each
    /// name, where it is a local, then each value carried.
    // tidy(as_it_stands): the value of a place of the rows, as made: the scrutinee, the local a
    // binder bound or a field of one; whether it is a local of the scope is a question of its form
    fn stood_for(
        check: &Walking<'_>,
        names: &[Named],
        carried: &[Handed<'_>],
    ) -> Stopping<Vec<Option<luminus_rules::Local>>> {
        let mut stands_for = Vec::with_capacity(names.len() + carried.len());
        for &(_, _, value) in names {
            stands_for.push(value.as_it_stands().local());
        }
        for &handed in carried {
            stands_for.push(Some(luminus_checker_asking::heads::standing(
                &check.checker,
                handed,
            )?));
        }
        Ok(stands_for)
    }

    /// The function type of the join point of a body several leaves take:
    /// the names of its row, at the types their places have on the first
    /// path, then the values used once around it that the body names, to
    /// the type of the `match`, each written over the binders that stand
    /// for what it names. A type of a name that names a place the row does
    /// not name has no binder to be written over: one path has it of its
    /// own (LUS2056).
    pub(super) fn join_signature<'s>(
        check: &mut Walking<'s>,
        (kind, body): (luminus_rules::terms::Kind, Node),
        (names, carried, facts): (&[Named], &[Handed<'s>], &[Value]),
        (expected, over_binders, meeting): (Expected, bool, Option<usize>),
    ) -> Stopping<Typed> {
        let statement = check.checker.here.statement();
        // Each binder stands for the local of a name's place, or of a
        // value carried: a type is written over the binders before it.
        let stands_for = Self::stood_for(check, names, carried)?;
        let mut given: Vec<(Option<&'s str>, Value, Option<luminus_rules::terms::Class>)> =
            Vec::new();
        for &(name, type_, _) in names {
            given.push((Some(statement.text(name)), type_, None));
        }
        for &handed in carried {
            let local = luminus_checker_asking::heads::standing(&check.checker, handed)?;
            let mark = check.checker.scope.mark_of_local(local);
            given.push((handed.name, check.checker.rules.local_type(local), mark));
        }
        let level = luminus_checker_asking::heads::WriterLevel::now(&check.asking());
        let naming =
            |open: usize| -> Vec<(luminus_rules::Local, luminus_rules::terms::BinderLevel)> {
                stands_for[..open]
                    .iter()
                    .enumerate()
                    .filter_map(|(position, local)| {
                        local.map(|local| (local, level.after(position).get()))
                    })
                    .collect()
            };
        let typed = luminus_checker_asking::function_drivers::function_type_driven(
            check,
            given.len() + facts.len(),
            Some(luminus_rules::KindStated::Given(kind)),
            (None, None),
            |check, position, _| {
                // A fact of the paths, after the names, is no name.
                if let Some(&fact) = position
                    .checked_sub(given.len())
                    .and_then(|at| facts.get(at))
                {
                    let Some(type_) = check
                        .checker
                        .rules
                        .writing()
                        .written_typed_naming(fact, &naming(given.len()))
                        .refused_as_none()?
                    else {
                        return Err(paths_disagree(&mut check.checker, body));
                    };
                    return Ok(BinderPart {
                        name: None,
                        mark: None,
                        constant: false,
                        type_,
                    });
                }
                let (name, type_, mark) = given[position];
                let Some(type_) = check
                    .checker
                    .rules
                    .writing()
                    .written_typed_naming(type_, &naming(position))
                    .refused_as_none()?
                else {
                    return Err(paths_disagree(&mut check.checker, body));
                };
                let name = name.map(|name| check.checker.rules.name(name));
                Ok::<_, Stop>(BinderPart {
                    name,
                    mark,
                    constant: false,
                    type_,
                })
            },
            |_, position, _, _| {
                Ok(match position < given.len() {
                    true => DefaultPart::Written,
                    false => DefaultPart::Found,
                })
            },
            |check, position, local| {
                let name = given.get(position).and_then(|(name, _, _)| *name);
                check.checker.scope.enter(name, local);
            },
            // A join point gives its type over its binders; a label gives
            // the type of its sequence. Where the meeting of the ends is
            // not decided, the join point's is an unknown under its
            // binders, which the meeting solves to what it decides, read
            // over them (`decision.rs`, `read_under`).
            |check, _| {
                if let Some(meeting) = meeting {
                    let typed = luminus_checker_tokens::call::checked::unknown_type(
                        check.checker(),
                        at_node(body),
                    )?;
                    let value = check.typing().value(&typed)?;
                    let inner = check
                        .checker
                        .rules
                        .converting()
                        .waits_on(value)?
                        .ok_or(Wrong::malformed())?;
                    let rebinding =
                        luminus_checker_asking::heads::Rebinding::standing_for(stands_for.clone());
                    crate::meetings::decision::read_under(
                        &mut check.meetings,
                        meeting,
                        (inner, rebinding),
                        (level, given.len()),
                    );
                    return Ok(typed);
                }
                let naming = if over_binders {
                    naming(given.len())
                } else {
                    Vec::new()
                };
                Ok(check
                    .checker
                    .rules
                    .writing()
                    .written_typed_naming(expected.type_(), &naming)?)
            },
        );
        Ok(typed?.0)
    }

    /// What each body of the rows is reached by (`reach`).
    fn reached(&mut self, check: &mut Walking<'_>, rows: &[Row]) -> Stopping<Map<Gives, Reached>> {
        let mut reached = Map::default();
        let places = self.places.len();
        let counted = check.nested(|check| self.reach(check, rows.to_vec(), &mut reached));
        self.places.truncate(places);
        counted?;
        Ok(reached)
    }

    /// The tree walked as `tree` writes it, writing nothing: at each
    /// split the constructors that have rows are asked whether they fit
    /// under the refinement of the path (`Check::probe`), and a branch
    /// for one that does not is no code; the default branch is code where
    /// some other constructor fits. Each leaf that is code counts its
    /// body.
    fn reach(
        &mut self,
        check: &mut Walking<'_>,
        rows: Vec<Row>,
        reached: &mut Map<Gives, Reached>,
    ) -> Stopping<()> {
        let rows = self.read(&mut check.checker, rows)?;
        let (place, pattern) = match rows.first() {
            None => return Ok(()),
            Some(first) => match first.tests.first() {
                Some(test) => (test.place, test.pattern),
                None => {
                    let entry = reached.entry(first.gives).or_insert(Reached {
                        live: 0,
                        names: Vec::new(),
                    });
                    if entry.live == 0 {
                        entry.names = first
                            .names
                            .iter()
                            .map(|&(name, at)| (name, self.places[at].type_, self.places[at].value))
                            .collect();
                    }
                    entry.live += 1;
                    return Ok(());
                }
            },
        };
        let Place { type_, value, .. } = self.places[place];
        match self.kind(check, place, pattern)? {
            Kind::Record => {
                let Some((fields, signs)) = field_signs(&mut check.checker, type_)? else {
                    return Err(Wrong::malformed().into());
                };
                let first = self.places.len();
                let split = self.split(check, &rows, place, &signs, first, |check, pattern| {
                    opens(check, type_, pattern, fields.of_tuple)?;
                    Ok(true)
                })?;
                self.dry_fields(check, type_, value, fields.count)?;
                check.nested(|check| self.reach(check, split, reached))
            }
            Kind::Through(count) => {
                let first = self.places.len();
                self.dry_fields(check, type_, value, count)?;
                let inner = first + count - 1;
                let rows = rows
                    .iter()
                    .map(|row| {
                        let mut row = row.clone();
                        for test in &mut row.tests {
                            if test.place == place {
                                test.place = inner;
                            }
                        }
                        row
                    })
                    .collect();
                check.nested(|check| self.reach(check, rows, reached))
            }
            Kind::Variant(constructors, of) => {
                let (numbers, own, default) = Self::arms(
                    check.checker(),
                    &rows,
                    place,
                    None,
                    of,
                    &constructors,
                    self.places[place].type_,
                )?;
                let environment = check.checker.rules.writer().environment_now();
                let places = self.places.len();
                for &number in &own {
                    let asked = (type_, value, number, environment);
                    let Some(counted) =
                        luminus_rules::Typing::probing(check, asked, |check, probe| {
                            let held = Self::held(&rows, &numbers, Arm::Constructor(number));
                            let signs = match check.typing().fields_at(type_, number)? {
                                Some(telescope) => {
                                    let all =
                                        check.checker.rules.converting().signature(&telescope)?;
                                    all[telescope.given() as usize..].to_vec()
                                }
                                None => Vec::new(),
                            };
                            let counted = self
                                .split(check, &held, place, &signs, places, |_, _| Ok(true))
                                .and_then(|split| {
                                    for &local in &probe.fields {
                                        let type_ = check.checker.rules.local_type(local);
                                        self.places.push(Place {
                                            at: Stands::Level(u32::MAX),
                                            type_,
                                            value: local.into(),
                                        });
                                    }
                                    check.nested(|check| self.reach(check, split, reached))
                                });
                            self.places.truncate(places);
                            counted
                        })?
                    else {
                        continue;
                    };
                    counted?;
                }
                if !default {
                    return Ok(());
                }
                // The default branch is code where a constructor with no
                // row of its own fits.
                for number in ConstructorNumber::each(constructors.len()) {
                    if own_row(&own, number) {
                        continue;
                    }
                    let asked = (type_, value, number, environment);
                    if luminus_rules::Typing::probing(check, asked, |_, _| ())?.is_some() {
                        let held = Self::held(&rows, &numbers, Arm::Default);
                        return check.nested(|check| self.reach(check, held, reached));
                    }
                }
                Ok(())
            }
        }
    }

    /// The places of the fields of a value of a record, a tuple type or
    /// some value of a type, for a walk that writes nothing.
    fn dry_fields(
        &mut self,
        check: &mut Walking<'_>,
        type_: Value,
        value: Value,
        count: usize,
    ) -> Stopping<()> {
        for field in 0..count as u32 {
            let (_, field_type) = check
                .checker
                .rules
                .counting()
                .field_type(type_, value, field)?;
            let field_value = check.typing().field_of(value, field)?;
            self.places.push(Place {
                at: Stands::Level(u32::MAX),
                type_: field_type,
                value: field_value,
            });
        }
        Ok(())
    }
}

/// The value a pattern made only of constructors stands for, at a type:
/// a constructor at the values of its fields, by position, or a tuple of
/// them; none for any other pattern, one with a name `as` gives among
/// them. O(the pattern).
fn pattern_value(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    pattern: Node,
    type_: Value,
) -> Stopping<Option<Value>> {
    let statement = check.checker.here.statement();
    match statement.pattern(pattern) {
        Pattern::Apart {
            head: Head::Constructor(name),
            fields,
            alias: None,
        } => {
            let Some((mentioned, _)) = luminus_checker_asking::shapes::called(
                &mut check.asking(),
                luminus_checker_asking::shapes::Stands::AsItStands,
                type_,
            )?
            else {
                return Ok(None);
            };
            let written = name.map(|name| statement.text(name));
            let Some(number) = check
                .checker
                .members
                .constructors(mentioned.block, mentioned.member)
                .and_then(|known| Constructor::numbered(known, written))
            else {
                return Ok(None);
            };
            let Some(mut record) = check
                .checker
                .rules
                .writing()
                .constructor_fields_of(type_, number)?
            else {
                return Ok(None);
            };
            for field in fields {
                let entry = statement.entry(field);
                if entry.name.is_some() {
                    return Ok(None);
                }
                let Some(of) = check.checker.rules.writing().next_record_field(&record)? else {
                    return Ok(None);
                };
                match check.nested(|check| pattern_value(&mut check.asking(), entry.value, of))? {
                    Some(value) => {
                        luminus_checker_asking::unify::give_record_field(
                            &mut check.asking(),
                            &mut record,
                            value,
                        )?;
                    }
                    None => return Ok(None),
                }
            }
            Ok(check.checker.rules.writing().record_value(&record)?)
        }
        Pattern::Apart {
            head: Head::Tuple,
            fields,
            alias: None,
        } => {
            let Some(luminus_rules::Fields {
                telescope: Some(_),
                count,
                ..
            }) = check.typing().fields(type_)?
            else {
                return Ok(None);
            };
            let entries: Vec<_> = fields
                .into_iter()
                .map(|field| statement.entry(field))
                .collect();
            if entries.len() != count || entries.iter().any(|entry| entry.name.is_some()) {
                return Ok(None);
            }
            let mut record = check.checker.rules.writing().tuple_fields(type_)?;
            for entry in entries {
                let Some(of) = check.checker.rules.writing().next_record_field(&record)? else {
                    return Ok(None);
                };
                match check.nested(|check| pattern_value(&mut check.asking(), entry.value, of))? {
                    Some(value) => {
                        luminus_checker_asking::unify::give_record_field(
                            &mut check.asking(),
                            &mut record,
                            value,
                        )?;
                    }
                    None => return Ok(None),
                }
            }
            Ok(check.checker.rules.writing().record_value(&record)?)
        }
        Pattern::Binder { .. }
        | Pattern::Apart { .. }
        | Pattern::Alternatives { .. }
        | Pattern::Error => Ok(None),
    }
}

/// `function (Equal(left, right)) -> Empty` at a type, written by the
/// rule of a function type.
fn difference(check: &mut Walking<'_>, node: Node, sides: [Value; 3]) -> Stopping<Value> {
    let typed = luminus_checker_asking::function_drivers::function_type_driven(
        check,
        1,
        Some(luminus_rules::KindStated::Given(
            luminus_rules::terms::Kind::Erased,
        )),
        (None, None),
        |check, _, _| {
            let equal = luminus_checker_asking::library::equal_of_role(
                &mut check.asking(),
                at_node(node),
                sides,
            )?;
            Ok::<_, Stop>(BinderPart {
                name: None,
                mark: None,
                constant: false,
                type_: check.checker.rules.writing().written_typed(equal)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.checker.scope.enter(None, local),
        |check, _| empty(check.tokens().checker, node),
    );
    let (typed, _) = typed?;
    Ok(check.typing().value(&typed)?)
}

/// Whether the sorted list of the constructors that have a row of their
/// own holds `number`. O(log of the list).
#[expect(
    clippy::disallowed_methods,
    reason = "the place of a number in a sorted list, which no step gives"
)]
// tidy(drops_error): the place of a constructor in a sorted list, which no step gives
fn own_row(own: &[ConstructorNumber], number: ConstructorNumber) -> bool {
    own.binary_search(&number).is_ok()
}
