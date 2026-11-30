//! Writes the document types of `src/documents.rs` from the JSON Schemas of
//! the specification.
//!
//! Each object of a schema becomes a struct, each list of strings a member
//! may hold an enum, and each union a `type` member tells apart an enum of
//! structs. A member that may be left out is an `Option`, and every such
//! member has a method of its name that states it.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use serde_json::{Map, Value};

type Schema = Map<String, Value>;

const KEYWORDS: &[&str] = &[
    "as", "box", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern", "false",
    "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref",
    "return", "self", "static", "struct", "super", "trait", "true", "type", "unsafe", "use",
    "where", "while",
];

/// A Rust type and whether it has a default value.
struct Type {
    text: String,
    defaultable: bool,
    /// Whether it holds whole numbers, which JSON may write as `5.0`.
    whole: bool,
}

impl Type {
    fn plain(text: &str) -> Self {
        Self::of(text.into(), true)
    }

    fn of(text: String, defaultable: bool) -> Self {
        Self {
            text,
            defaultable,
            whole: false,
        }
    }
}

/// An enum of strings, named once every place that uses it is known.
struct Strings {
    values: Vec<String>,
    description: Option<String>,
    /// The struct and member of each use, in the order met.
    uses: Vec<(String, String)>,
}

pub struct Generator {
    definitions: Schema,
    /// The declarations written so far, by type name.
    declared: BTreeMap<String, String>,
    /// Whether each named definition has a default, once it is declared.
    named: BTreeMap<String, bool>,
    strings: Vec<Strings>,
}

fn object(value: &Value) -> &Schema {
    value.as_object().expect("a schema that is an object")
}

fn text<'a>(schema: &'a Schema, key: &str) -> Option<&'a str> {
    schema.get(key).and_then(Value::as_str)
}

fn pascal(name: &str) -> String {
    let mut letters = name.chars();
    letters.next().map_or_else(String::new, |first| {
        first.to_uppercase().chain(letters).collect()
    })
}

fn snake(name: &str) -> String {
    let mut result = String::new();
    for letter in name.chars() {
        if letter.is_uppercase() {
            result.push('_');
        }
        result.extend(letter.to_lowercase());
    }
    result
}

/// The name of a member as a field and as the method that states it.
fn field(name: &str) -> String {
    let field = if name == "type" {
        "kind".into()
    } else {
        snake(name)
    };
    assert!(
        !KEYWORDS.contains(&field.as_str()),
        "the member `{name}` is a Rust keyword; give it a field name"
    );
    field
}

/// The name of one item of a list member, such as `Plane` for `planes`.
fn singular(member: &str) -> String {
    let stem = member
        .strip_suffix("xes")
        .map(|stem| format!("{stem}x"))
        .or_else(|| member.strip_suffix('s').map(str::to_owned))
        .unwrap_or_else(|| member.to_owned());
    pascal(&stem)
}

/// The variant a string value names: its words run together, each
/// capitalized, with an acronym as one word.
fn variant(value: &str) -> String {
    let mut result = String::new();
    for word in value.split(|letter: char| !letter.is_ascii_alphanumeric()) {
        let acronym = word.len() > 1 && word.chars().all(|letter| letter.is_ascii_uppercase());
        let word = if acronym {
            word.to_lowercase()
        } else {
            word.to_owned()
        };
        result.push_str(&pascal(&word));
    }
    result
}

fn comment(description: Option<&str>, default: Option<&Value>, indent: &str) -> String {
    let mut lines = String::new();
    if let Some(description) = description {
        writeln!(
            lines,
            "{indent}/// {}",
            description.replace('[', "\\[").replace(']', "\\]")
        )
        .unwrap();
    }
    if let Some(default) = default {
        if !lines.is_empty() {
            writeln!(lines, "{indent}///").unwrap();
        }
        writeln!(lines, "{indent}/// Left out, it is `{default}`.").unwrap();
    }
    lines
}

/// The values a schema allows a string to take, when it lists them.
fn listed(schema: &Schema) -> Option<Vec<String>> {
    let values = match (schema.get("const"), schema.get("enum")) {
        (Some(only), _) => vec![only.clone()],
        (None, Some(Value::Array(values))) => values.clone(),
        _ => return None,
    };
    values
        .iter()
        .map(|value| value.as_str().map(str::to_owned))
        .collect()
}

/// The variants of a union that a `type` member tells apart, by its value.
fn tagged(schema: &Schema) -> Option<Vec<(String, &Schema)>> {
    let variants = schema.get("oneOf")?.as_array()?;
    variants
        .iter()
        .map(|variant| {
            let variant = variant.as_object()?;
            let tag = variant
                .get("properties")?
                .get("type")?
                .get("const")?
                .as_str()?;
            Some((tag.to_owned(), variant))
        })
        .collect()
}

impl Generator {
    pub fn new(definitions: &Value) -> Self {
        Self {
            definitions: object(definitions).clone(),
            declared: BTreeMap::new(),
            named: BTreeMap::new(),
            strings: Vec::new(),
        }
    }

    /// Declares the type of a document, whose schema names it by its title.
    pub fn document(&mut self, schema: &Value) {
        let schema = object(schema);
        let name = text(schema, "title").expect("a document schema with a title");
        self.structure(name, schema, &BTreeSet::new());
    }

    /// The declarations, with every enum of strings named.
    pub fn finish(mut self) -> String {
        for name in self.definitions.keys().cloned().collect::<Vec<_>>() {
            self.definition(&name);
        }
        let mut names = BTreeMap::new();
        let mut text = String::new();
        for (index, strings) in self.strings.iter().enumerate() {
            // An enum used in one place is named for it, and one used in
            // several for the shortest of the members that hold it.
            let places: BTreeSet<_> = strings.uses.iter().collect();
            let (parent, member) = places
                .iter()
                .min_by_key(|(_, member)| (member.len(), member.as_str()))
                .expect("an enum that is used");
            let name = if places.len() == 1 {
                format!("{parent}{}", pascal(member))
            } else {
                pascal(member)
            };
            let previous = names.insert(name.clone(), index);
            assert!(
                previous.is_none() && !self.declared.contains_key(&name),
                "two types are named {name}; give one another name"
            );
            if places.len() == 1 {
                text.push_str(&comment(strings.description.as_deref(), None, ""));
            }
            let default = if strings.values.len() == 1 {
                ", Default"
            } else {
                ""
            };
            writeln!(
                text,
                "#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize{default})]"
            )
            .unwrap();
            writeln!(text, "pub enum {name} {{").unwrap();
            for value in &strings.values {
                if strings.values.len() == 1 {
                    text.push_str("    #[default]\n");
                }
                writeln!(
                    text,
                    "    #[serde(rename = {value:?})]\n    {},",
                    variant(value)
                )
                .unwrap();
            }
            text.push_str("}\n\n");
        }
        for declaration in self.declared.values() {
            text.push_str(declaration);
            text.push('\n');
        }
        for (name, index) in &names {
            text = text.replace(&format!("<<{index}>>"), name);
        }
        text
    }

    /// The enum of the strings a member may hold, as a place to be named.
    fn strings(
        &mut self,
        schema: &Schema,
        values: Vec<String>,
        parent: &str,
        member: &str,
    ) -> Type {
        let place = (parent.to_owned(), member.to_owned());
        let index = match self.strings.iter().position(|held| held.values == values) {
            Some(index) => index,
            None => {
                self.strings.push(Strings {
                    values,
                    description: text(schema, "description").map(str::to_owned),
                    uses: Vec::new(),
                });
                self.strings.len() - 1
            }
        };
        self.strings[index].uses.push(place);
        Type::of(
            format!("<<{index}>>"),
            self.strings[index].values.len() == 1,
        )
    }

    /// The type of a named definition, declared the first time it is met.
    fn definition(&mut self, name: &str) -> Type {
        let schema = self
            .definitions
            .get(name)
            .unwrap_or_else(|| panic!("no definition named {name}"))
            .clone();
        let schema = object(&schema);
        let type_name = pascal(name);
        // A definition that is a number, a string, or a list of them needs
        // no type of its own.
        if schema.get("properties").is_none()
            && schema.get("oneOf").is_none()
            && schema.get("anyOf").is_none()
        {
            let inner = self.value(schema, &type_name, name);
            if text(schema, "type") != Some("array") {
                return inner;
            }
            self.declared.entry(type_name.clone()).or_insert_with(|| {
                format!(
                    "{}pub type {type_name} = {};\n",
                    comment(text(schema, "description"), None, ""),
                    inner.text
                )
            });
            return Type::of(type_name, inner.defaultable);
        }
        if let Some(&defaultable) = self.named.get(name) {
            return Type::of(type_name, defaultable);
        }
        // An expression holds expressions, so it is declared before its
        // members are read.
        self.named.insert(name.to_owned(), false);
        let defaultable = if name == "expression" {
            self.expression(schema);
            false
        } else if let Some(variants) = tagged(schema) {
            self.union(&type_name, schema, &variants);
            false
        } else {
            self.structure(&type_name, schema, &BTreeSet::new())
        };
        self.named.insert(name.to_owned(), defaultable);
        Type::of(type_name, defaultable)
    }

    /// The type of a member's value.
    fn value(&mut self, schema: &Schema, parent: &str, member: &str) -> Type {
        if let Some(reference) = text(schema, "$ref") {
            let name = reference
                .rsplit('/')
                .next()
                .expect("a reference to a definition");
            return self.definition(name);
        }
        if let Some(values) = listed(schema) {
            return self.strings(schema, values, parent, member);
        }
        if schema.get("oneOf").is_some() && schema.get("properties").is_none() {
            let merged = self.merged(schema);
            let name = format!("{parent}{}", pascal(member));
            let defaultable = self.structure(&name, &merged, &BTreeSet::new());
            return Type::of(name, defaultable);
        }
        match text(schema, "type") {
            Some("number") => Type::plain("f64"),
            Some("integer") => {
                let wide = schema
                    .get("maximum")
                    .and_then(Value::as_u64)
                    .is_none_or(|maximum| maximum > u64::from(u32::MAX));
                Type {
                    whole: true,
                    ..Type::plain(if wide { "u64" } else { "u32" })
                }
            }
            Some("string") => Type::plain("String"),
            Some("boolean") => Type::plain("bool"),
            Some("array") => {
                let items = schema.get("items").map(object).cloned().unwrap_or_default();
                let item = if items.get("properties").is_some() {
                    self.item(&items, parent, member)
                } else {
                    self.value(&items, parent, member)
                };
                let count = |key: &str| schema.get(key).and_then(Value::as_u64);
                match (count("minItems"), count("maxItems")) {
                    (Some(least), Some(most)) if least == most => Type {
                        whole: item.whole,
                        ..Type::of(format!("[{}; {least}]", item.text), item.defaultable)
                    },
                    _ => Type {
                        whole: item.whole,
                        ..Type::plain(&format!("Vec<{}>", item.text))
                    },
                }
            }
            Some("object") if schema.get("properties").is_some() => {
                let name = format!("{parent}{}", pascal(member));
                let defaultable = self.structure(&name, schema, &BTreeSet::new());
                Type::of(name, defaultable)
            }
            Some("object") => match schema.get("additionalProperties") {
                Some(Value::Object(values)) => {
                    let value = self.value(values, parent, member);
                    Type::plain(&format!("BTreeMap<String, {}>", value.text))
                }
                _ => Type::plain("serde_json::Map<String, serde_json::Value>"),
            },
            _ => Type::plain("serde_json::Value"),
        }
    }

    /// The type of one item of a list of objects: a name with a value, or a
    /// struct named for the list.
    fn item(&mut self, schema: &Schema, parent: &str, member: &str) -> Type {
        let properties = object(&schema["properties"]);
        let pair = properties.len() == 2
            && properties.contains_key("name")
            && properties.contains_key("value");
        if pair {
            let value = self.value(object(&properties["value"]), parent, member);
            return Type::of(format!("Named<{}>", value.text), value.defaultable);
        }
        let name = format!("{parent}{}", singular(member));
        let defaultable = self.structure(&name, schema, &BTreeSet::new());
        Type::of(name, defaultable)
    }

    /// One object that holds what any variant of a union may: each member
    /// the variants list, required where every variant requires it.
    fn merged(&self, schema: &Schema) -> Schema {
        let variants: Vec<&Schema> = schema["oneOf"]
            .as_array()
            .expect("a union of variants")
            .iter()
            .map(object)
            .collect();
        let mut properties = Schema::new();
        for variant in &variants {
            for (name, member) in object(&variant["properties"]) {
                match (
                    properties.get(name).map(object).and_then(listed),
                    listed(object(member)),
                ) {
                    (Some(mut held), Some(more)) => {
                        held.extend(more);
                        properties.insert(name.clone(), serde_json::json!({ "enum": held }));
                    }
                    (None, _) if !properties.contains_key(name) => {
                        properties.insert(name.clone(), member.clone());
                    }
                    _ => assert_eq!(
                        &properties[name], member,
                        "the variants of a union disagree about `{name}`"
                    ),
                }
            }
        }
        let required: Vec<Value> = properties
            .keys()
            .filter(|name| {
                variants.iter().all(|variant| {
                    variant
                        .get("required")
                        .and_then(Value::as_array)
                        .is_some_and(|required| required.iter().any(|held| held == name.as_str()))
                })
            })
            .map(|name| Value::String(name.clone()))
            .collect();
        let mut merged = Schema::new();
        if let Some(description) = schema.get("description") {
            merged.insert("description".into(), description.clone());
        }
        merged.insert("properties".into(), Value::Object(properties));
        merged.insert("required".into(), Value::Array(required));
        merged.insert("additionalProperties".into(), Value::Bool(false));
        merged
    }

    /// Declares a struct for an object, leaving out the members named, and
    /// returns whether it has a default.
    fn structure(&mut self, name: &str, schema: &Schema, omitted: &BTreeSet<&str>) -> bool {
        let required: BTreeSet<&str> = schema
            .get("required")
            .and_then(Value::as_array)
            .map(|names| names.iter().filter_map(Value::as_str).collect())
            .unwrap_or_default();
        let mut fields = String::new();
        let mut setters = String::new();
        let mut defaultable = true;
        for (member, value) in object(&schema["properties"]) {
            if omitted.contains(member.as_str()) {
                continue;
            }
            let value = object(value);
            let kind = self.value(value, name, member);
            let field = field(member);
            // A number or a truth value is taken as it is, so that a literal
            // is read as the member's type.
            let scalar = matches!(kind.text.as_str(), "f64" | "u32" | "u64" | "bool");
            let taken = if scalar {
                kind.text.clone()
            } else {
                format!("impl Into<{}>", kind.text)
            };
            let into = if scalar { "" } else { ".into()" };
            let description = text(value, "description");
            fields.push_str(&comment(description, value.get("default"), "    "));
            let mut attributes = Vec::new();
            if field != *member {
                attributes.push(format!("rename = {member:?}"));
            }
            if kind.whole {
                attributes.push("deserialize_with = \"whole\"".into());
            }
            if required.contains(member.as_str()) {
                defaultable &= kind.defaultable;
                if !attributes.is_empty() {
                    writeln!(fields, "    #[serde({})]", attributes.join(", ")).unwrap();
                }
                writeln!(fields, "    pub {field}: {},", kind.text).unwrap();
                writeln!(
                    setters,
                    "    pub fn {field}(mut self, value: {taken}) -> Self {{\n        self.{field} = value{into};\n        self\n    }}"
                )
                .unwrap();
            } else {
                attributes.push("default".into());
                attributes.push("skip_serializing_if = \"Option::is_none\"".into());
                writeln!(fields, "    #[serde({})]", attributes.join(", ")).unwrap();
                writeln!(fields, "    pub {field}: Option<{}>,", kind.text).unwrap();
                writeln!(
                    setters,
                    "    pub fn {field}(mut self, value: {taken}) -> Self {{\n        self.{field} = Some(value{into});\n        self\n    }}"
                )
                .unwrap();
            }
        }
        let mut declaration = comment(text(schema, "description"), None, "");
        let default = if defaultable { ", Default" } else { "" };
        writeln!(
            declaration,
            "#[derive(Clone, Debug, PartialEq, Serialize, Deserialize{default})]"
        )
        .unwrap();
        if schema.get("additionalProperties") == Some(&Value::Bool(false)) {
            declaration.push_str("#[serde(deny_unknown_fields)]\n");
        }
        write!(
            declaration,
            "pub struct {name} {{\n{fields}}}\n\n/// Each method states the member of its name.\nimpl {name} {{\n{setters}}}\n"
        )
        .unwrap();
        let previous = self.declared.insert(name.to_owned(), declaration);
        assert!(previous.is_none(), "two types are named {name}");
        defaultable
    }

    /// Declares an enum of the structs a `type` member tells apart.
    fn union(&mut self, name: &str, schema: &Schema, variants: &[(String, &Schema)]) {
        let mut declaration = comment(text(schema, "description"), None, "");
        declaration.push_str(
            "#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]\n#[serde(tag = \"type\")]\n",
        );
        writeln!(declaration, "pub enum {name} {{").unwrap();
        let mut conversions = String::new();
        for (tag, variant) in variants {
            let held = format!("{tag}{name}");
            self.structure(&held, variant, &BTreeSet::from(["type"]));
            writeln!(declaration, "    {tag}({held}),").unwrap();
            writeln!(
                conversions,
                "\nimpl From<{held}> for {name} {{\n    fn from(value: {held}) -> Self {{\n        Self::{tag}(value)\n    }}\n}}"
            )
            .unwrap();
        }
        declaration.push_str("}\n");
        declaration.push_str(&conversions);
        self.declared.insert(name.to_owned(), declaration);
    }

    /// Declares an expression: a number, a name, something a cell knows, or
    /// an operation on expressions.
    fn expression(&mut self, schema: &Schema) {
        let mut members = BTreeSet::new();
        let mut cells = None;
        let mut operations = Vec::new();
        for variant in schema["anyOf"]
            .as_array()
            .expect("the forms of an expression")
        {
            let variant = object(variant);
            let Some(properties) = variant.get("properties").map(object) else {
                assert_eq!(text(variant, "$ref"), Some("#/$defs/real"));
                continue;
            };
            members.extend(properties.keys().cloned());
            if let Some(cell) = properties.get("cell") {
                cells = Some(self.strings(
                    object(cell),
                    listed(object(cell)).unwrap(),
                    "Expression",
                    "cell",
                ));
            }
            if let Some(operation) = properties.get("op") {
                operations.extend(listed(object(operation)).expect("the operations of a form"));
            }
        }
        let expected = ["args", "cell", "op", "property", "signal", "species"];
        assert!(
            members.iter().map(String::as_str).eq(expected),
            "the forms of an expression have changed; rust/codegen/documents.rs must follow"
        );
        let cell = cells.expect("what a cell knows").text;
        let operation = self
            .strings(&Schema::new(), operations, "Expression", "op")
            .text;
        let description = comment(text(schema, "description"), None, "");
        self.declared.insert(
            "Expression".into(),
            format!(
                "{description}#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]\n#[serde(untagged, deny_unknown_fields)]\npub enum Expression {{\n    Constant(f64),\n    Signal {{ signal: String }},\n    Species {{ species: String }},\n    Property {{ property: String }},\n    /// What a cell knows about itself.\n    Cell {{ cell: {cell} }},\n    /// An operation on one, two, or three expressions.\n    Operation {{ op: {operation}, args: Vec<Expression> }},\n}}\n"
            ),
        );
    }
}
