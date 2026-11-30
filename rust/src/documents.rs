//! The `Model` and `Run` documents of the specification in `spec/`, as types
//! that are read and written with `serde`.
//!
//! The types are written from the specification's JSON Schemas when the crate
//! is built, so they hold exactly the members the schemas do. A member that
//! may be left out is an `Option`, and is left out of the JSON when it is
//! `None`. Each type has a method for every member, which states it:
//!
//! ```
//! use microsimulator::documents::{Founder, TrapChannelDevice};
//!
//! let founder = Founder::default().position([35.0, 0.0, 0.0]).length(3.5);
//! let device = TrapChannelDevice::default().channel_width(20.0);
//! assert_eq!(founder.length, Some(3.5));
//! assert_eq!(serde_json::to_string(&device).unwrap(), r#"{"channelWidth":20.0}"#);
//! ```
//!
//! A type checks the shape of a document and not its values: a rate that is
//! not finite, or a name that nothing declares, is found by
//! [`validate`](crate::validate).

use std::collections::BTreeMap;

use serde::de::{DeserializeOwned, Error as _};
use serde::{Deserialize, Deserializer, Serialize};
use serde_json::Value;

/// A value with the name of the signal, species, or property it belongs to.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Named<T> {
    pub name: String,
    pub value: T,
}

impl<T> Named<T> {
    pub fn new(name: impl Into<String>, value: impl Into<T>) -> Self {
        Self {
            name: name.into(),
            value: value.into(),
        }
    }
}

/// Writes each number that JSON holds as a fraction with no fractional part,
/// such as `5.0`, as the whole number it is.
fn made_whole(value: &mut Value) {
    match value {
        Value::Number(number) if number.is_f64() => {
            let held = number.as_f64().unwrap_or(f64::NAN);
            // Every whole number below 2^53 is held exactly.
            if held >= 0.0 && held.fract() == 0.0 && held < 9_007_199_254_740_992.0 {
                *value = Value::from(held as u64);
            }
        }
        Value::Array(items) => items.iter_mut().for_each(made_whole),
        _ => {}
    }
}

/// Reads a member that holds whole numbers. JSON has one kind of number, so
/// a document may write a count as `5` or as `5.0`.
fn whole<'de, D: Deserializer<'de>, T: DeserializeOwned>(deserializer: D) -> Result<T, D::Error> {
    let mut value = Value::deserialize(deserializer)?;
    made_whole(&mut value);
    serde_json::from_value(value).map_err(D::Error::custom)
}

include!(concat!(env!("OUT_DIR"), "/documents.rs"));
