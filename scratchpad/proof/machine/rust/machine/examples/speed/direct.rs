//! The checker of `scratchpad/questions/direct.rs`, as it stands: what
//! the speed of the rules is measured against, as session #1034 measured
//! the old prototype against it. It is kept whole, so some of it is not
//! used here.

#![allow(dead_code)]

use std::rc::Rc;

pub enum Term {
    Variable(u32),
    Constant(usize),
    Function(Rc<Term>, Rc<Term>),
    FunctionType(Rc<Term>, Rc<Term>),
    Call(Rc<Term>, Rc<Term>),
    Natural,
    Zero,
}

pub enum Value {
    Free(u32),
    Call(Rc<Value>, Rc<Value>),
    Function(Closure),
    FunctionType(Rc<Value>, Closure),
    Natural,
    Zero,
    Sort,
}

pub struct Closure(Environment, Rc<Term>);

type Environment = Option<Rc<Node>>;

pub struct Node {
    value: Rc<Value>,
    rest: Environment,
}

/// The type and the value of each constant.
pub struct Constants(pub Vec<(Rc<Value>, Rc<Value>)>);

pub struct Context<'c> {
    pub constants: &'c Constants,
    environment: Environment,
    types: Vec<Rc<Value>>,
}

type Checked<T> = Result<T, &'static str>;

fn bound(value: Rc<Value>, rest: &Environment) -> Environment {
    Some(Rc::new(Node {
        value,
        rest: rest.clone(),
    }))
}

pub fn value(term: &Term, environment: &Environment, constants: &Constants) -> Rc<Value> {
    match term {
        Term::Variable(index) => {
            let mut at = environment.as_ref().expect("a variable that is open");
            for _ in 0..*index {
                at = at.rest.as_ref().expect("a variable that is open");
            }
            at.value.clone()
        }
        Term::Constant(name) => constants.0[*name].1.clone(),
        Term::Function(_, body) => {
            Rc::new(Value::Function(Closure(environment.clone(), body.clone())))
        }
        Term::FunctionType(parameter, result) => Rc::new(Value::FunctionType(
            value(parameter, environment, constants),
            Closure(environment.clone(), result.clone()),
        )),
        Term::Call(function, argument) => applied(
            &value(function, environment, constants),
            value(argument, environment, constants),
            constants,
        ),
        Term::Natural => Rc::new(Value::Natural),
        Term::Zero => Rc::new(Value::Zero),
    }
}

fn given(closure: &Closure, argument: Rc<Value>, constants: &Constants) -> Rc<Value> {
    value(&closure.1, &bound(argument, &closure.0), constants)
}

fn applied(function: &Rc<Value>, argument: Rc<Value>, constants: &Constants) -> Rc<Value> {
    match &**function {
        Value::Function(closure) => given(closure, argument, constants),
        _ => Rc::new(Value::Call(function.clone(), argument)),
    }
}

fn same(left: &Rc<Value>, right: &Rc<Value>, depth: u32, constants: &Constants) -> bool {
    let open = |closure: &Closure| given(closure, Rc::new(Value::Free(depth)), constants);
    match (&**left, &**right) {
        (Value::Free(left), Value::Free(right)) => left == right,
        (Value::Call(left, on_left), Value::Call(right, on_right)) => {
            same(left, right, depth, constants) && same(on_left, on_right, depth, constants)
        }
        (Value::Function(left), Value::Function(right)) => {
            same(&open(left), &open(right), depth + 1, constants)
        }
        (Value::FunctionType(left, to_left), Value::FunctionType(right, to_right)) => {
            same(left, right, depth, constants)
                && same(&open(to_left), &open(to_right), depth + 1, constants)
        }
        (Value::Natural, Value::Natural)
        | (Value::Zero, Value::Zero)
        | (Value::Sort, Value::Sort) => true,
        _ => false,
    }
}

impl<'c> Context<'c> {
    pub fn new(constants: &'c Constants) -> Self {
        Context {
            constants,
            environment: None,
            types: Vec::new(),
        }
    }

    fn under<T>(&mut self, type_: Rc<Value>, inside: impl FnOnce(&mut Self, Rc<Value>) -> T) -> T {
        let variable = Rc::new(Value::Free(self.types.len() as u32));
        let outer = self.environment.clone();
        self.environment = bound(variable.clone(), &outer);
        self.types.push(type_);
        let answer = inside(self, variable);
        self.types.pop();
        self.environment = outer;
        answer
    }

    /// Checks a term against a type, and gives the value of the term.
    pub fn check(&mut self, term: &Term, expected: &Rc<Value>) -> Checked<Rc<Value>> {
        if let (Term::Function(parameter, body), Value::FunctionType(wanted, result)) =
            (term, &**expected)
        {
            self.infer(parameter)?;
            let parameter = value(parameter, &self.environment, self.constants);
            if !same(wanted, &parameter, self.types.len() as u32, self.constants) {
                return Err("the parameter is of another type");
            }
            let constants = self.constants;
            self.under(parameter, |context, variable| {
                context.check(body, &given(result, variable, constants))
            })?;
            return Ok(Rc::new(Value::Function(Closure(
                self.environment.clone(),
                body.clone(),
            ))));
        }
        let (found, value) = self.infer(term)?;
        if same(&found, expected, self.types.len() as u32, self.constants) {
            Ok(value)
        } else {
            Err("of another type")
        }
    }

    /// The type of a term and its value.
    pub fn infer(&mut self, term: &Term) -> Checked<(Rc<Value>, Rc<Value>)> {
        let sort = || Rc::new(Value::Sort);
        match term {
            Term::Variable(index) => {
                let mut at = self.environment.as_ref().expect("a variable that is open");
                for _ in 0..*index {
                    at = at.rest.as_ref().expect("a variable that is open");
                }
                Ok((
                    self.types[self.types.len() - 1 - *index as usize].clone(),
                    at.value.clone(),
                ))
            }
            Term::Constant(name) => Ok(self.constants.0[*name].clone()),
            Term::Call(function, argument) => {
                let (function_type, function) = self.infer(function)?;
                let Value::FunctionType(parameter, result) = &*function_type else {
                    return Err("what is called is not a function");
                };
                let argument = self.check(argument, parameter)?;
                Ok((
                    given(result, argument.clone(), self.constants),
                    applied(&function, argument, self.constants),
                ))
            }
            Term::FunctionType(parameter, result) => {
                let parameter_value = self.check(parameter, &sort())?;
                self.under(parameter_value.clone(), |context, _| {
                    context.check(result, &sort())
                })?;
                Ok((
                    sort(),
                    Rc::new(Value::FunctionType(
                        parameter_value,
                        Closure(self.environment.clone(), result.clone()),
                    )),
                ))
            }
            Term::Natural => Ok((sort(), Rc::new(Value::Natural))),
            Term::Zero => Ok((Rc::new(Value::Natural), Rc::new(Value::Zero))),
            Term::Function(..) => Err("a function is typed against the type expected of it"),
        }
    }
}
