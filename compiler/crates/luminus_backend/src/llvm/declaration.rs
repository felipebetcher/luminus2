//! How a call of a C function of a prototype crosses on a target, as
//! the target's ABI says (`c_abi.rs`), and the `declare` line and the
//! names of an entry's parameters that crossing gives.
//!
//! Time: O(the scalars of the prototype). Space: its crossing and its
//! text.

use crate::code::c_layout::c_layout;
use crate::llvm::c_abi::{Crossed, Crossing, Part, Shape};
use crate::llvm::{arm64, x86_64};
use luminus_copies::{CType, Prototype};
use luminus_target::Target;

/// How a call of a C function of `prototype` crosses on `target`, none
/// where a type has no layout of the machine.
pub(super) fn shape(prototype: &Prototype, target: Target) -> Option<Shape> {
    let laid = |c_type: &CType| c_layout(c_type);
    let result = match prototype.result() {
        Some(c_type) => Some((c_type, laid(c_type)?)),
        None => None,
    };
    let parameters = prototype
        .parameters()
        .iter()
        .map(|c_type| Some((c_type, laid(c_type)?)))
        .collect::<Option<Vec<_>>>()?;
    let (crossed, crossings) = match target {
        Target::Arm64Apple => arm64::crossings(result.as_ref(), &parameters)?,
        Target::X86_64Linux => x86_64::crossings(result.as_ref(), &parameters)?,
    };
    let named = prototype.variadic().unwrap_or(parameters.len());
    let parameters = parameters
        .into_iter()
        .zip(crossings)
        .map(|((_, layout), crossing)| Crossed { layout, crossing })
        .collect();
    Some(Shape {
        parameters,
        named,
        variadic: prototype.variadic().is_some(),
        result: result
            .zip(crossed)
            .map(|((_, layout), crossing)| Crossed { layout, crossing }),
    })
}

/// What a declaration of a C function of a shape says of the types its
/// convention passes.
pub(super) struct Declaration {
    /// The attributes of the result: how it is widened.
    pub(super) attributes: &'static str,
    pub(super) result: String,
    /// The type of each parameter, then its attributes.
    pub(super) parameters: Vec<(String, String)>,
    pub(super) variadic: bool,
}

impl Declaration {
    pub(super) fn of(shape: &Shape) -> Self {
        let mut parameters = Vec::new();
        let (attributes, result) = match shape
            .result
            .as_ref()
            .map(|result| (result, &result.crossing))
        {
            None => ("", "void".to_owned()),
            Some((_, Crossing::Scalar { text, extension })) => {
                let attributes = match *extension {
                    " signext" => "signext ",
                    " zeroext" => "zeroext ",
                    _ => "",
                };
                (attributes, (*text).to_owned())
            }
            Some((_, Crossing::Parts(parts))) => ("", parts_type(parts)),
            Some((result, Crossing::Memory { align, .. })) => {
                parameters.push((
                    "ptr".to_owned(),
                    format!(" sret([{} x i8]) align {align}", result.layout.size),
                ));
                ("", "void".to_owned())
            }
        };
        for crossed in &shape.parameters[..shape.named] {
            match &crossed.crossing {
                Crossing::Scalar { text, extension } => {
                    parameters.push(((*text).to_owned(), (*extension).to_owned()));
                }
                Crossing::Parts(parts) => {
                    parameters.extend(parts.iter().map(|part| (part.text.clone(), String::new())));
                }
                Crossing::Memory { byval: true, align } => parameters.push((
                    "ptr".to_owned(),
                    format!(" byval([{} x i8]) align {align}", crossed.layout.size),
                )),
                Crossing::Memory { byval: false, .. } => {
                    parameters.push(("ptr".to_owned(), String::new()));
                }
            }
        }
        Self {
            attributes,
            result,
            parameters,
            variadic: shape.variadic,
        }
    }

    /// Each parameter, with its attributes or as its type alone, and
    /// `...` where it stands.
    pub(super) fn parameters(&self, attributes: bool) -> Vec<String> {
        let mut written: Vec<String> = self
            .parameters
            .iter()
            .map(|(text, attribute)| {
                if attributes {
                    format!("{text}{attribute}")
                } else {
                    text.clone()
                }
            })
            .collect();
        if self.variadic {
            written.push("...".to_owned());
        }
        written
    }
}

/// The name of each parameter of an entry of a shape, in the order of
/// its declaration: the address of the result where it is given through
/// one, then `%cP` of the parameter `P`, or `%cP.K` of its part `K`.
pub(super) fn entry_names(shape: &Shape) -> Vec<String> {
    let mut names = Vec::new();
    if let Some(Crossed {
        crossing: Crossing::Memory { .. },
        ..
    }) = &shape.result
    {
        names.push("%ret".to_owned());
    }
    for (place, crossed) in shape.parameters.iter().enumerate() {
        match &crossed.crossing {
            Crossing::Parts(parts) => {
                names.extend((0..parts.len()).map(|part| format!("%c{place}.{part}")));
            }
            Crossing::Scalar { .. } | Crossing::Memory { .. } => names.push(format!("%c{place}")),
        }
    }
    names
}

/// The type of parts given back together: the one, or the literal
/// struct of several.
pub(super) fn parts_type(parts: &[Part]) -> String {
    match parts {
        [one] => one.text.clone(),
        several => {
            let texts: Vec<&str> = several.iter().map(|part| part.text.as_str()).collect();
            format!("{{ {} }}", texts.join(", "))
        }
    }
}
