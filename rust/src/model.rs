//! States a model with builders, in the verbs of the Python and C++ model
//! API, and runs it.
//!
//! A model is strains, the environment they live in, and how they push on
//! each other. Each builder's verbs take the builder and return it, so that
//! they chain, and a [`ModelBuilder`] gives the [`Model`](documents::Model)
//! or [`Run`](documents::Run) document of what was stated, or runs it.
//!
//! ```no_run
//! use microsimulator::model::*;
//!
//! # fn main() -> Result<(), microsimulator::Error> {
//! let nutrient = signal("nutrient");
//!
//! let ecoli = strain("E. coli")
//!     .grows(monod(&nutrient, 1.0, 5.0))
//!     .consumes(&nutrient, growth_yield(0.5))
//!     .divides_at(uniform(3.2, 3.8));
//!
//! // A channel along y, and a trap off its side halfway along.
//! let device = LayoutDevice::default()
//!     .boxes([
//!         LayoutDeviceBox::default().low([0.0, 0.0, 0.0]).high([20.0, 120.0, 1.5]),
//!         LayoutDeviceBox::default().low([20.0, 50.0, 0.0]).high([60.0, 70.0, 1.5]),
//!     ])
//!     .size([60.0, 120.0])
//!     .ports([
//!         Port::default().side(Face::YLower).speed(20.0),
//!         Port::default().side(Face::YUpper),
//!     ]);
//! let chip = layout(device)
//!     .carrying(&nutrient, Medium::default().diffusion(40.0).inlet(10.0).initial(10.0))
//!     .removing_cells_where(abs(cell::y() - 60.0).greater_than(50.0));
//!
//! let report = model("trap")
//!     .inside(chip)
//!     .inoculate(&ecoli, [Founder::default().position([55.0, 60.0, 0.75]).length(3.5)])
//!     .mechanics(Mechanics::default().load(linear_load(200.0)))
//!     .run(&RunOptions::default().seed(42).time_step(0.02).steps(1000).output("trap.json"))?;
//! # Ok(())
//! # }
//! ```
//!
//! A signal's coating can only be stated once in a document. Use
//! [`ModelBuilder::try_document`] to report conflicting material declarations.
//! The engine says what stops a document from being run: [`validate`](crate::validate)
//! lists each fault at its place in the document, and making a session of a
//! document that cannot be run is an error.
//!
//! # Expressions
//!
//! A rule is an [`Expr`] over signals, species, properties, and what a
//! [`cell`] knows about itself. Arithmetic is written with `+`, `-`, `*`,
//! `/`, and unary `-`, and a number stands for itself on either side.
//! Comparisons and logic are methods, because Rust's comparison operators
//! give a `bool`.
//!
//! ```
//! use microsimulator::model::*;
//!
//! let repressor = species("repressor");
//! let rate = 4.0 / (4.0 + &repressor * &repressor);
//! let dense = cell::length().greater_than(3.0).and(repressor.less_than(1.0));
//! # let _ = (rate, dense);
//! ```

use std::ops::{Add, Deref, Div, Mul, Neg, Sub};

use crate::documents::{self, Expression, ExpressionCell, ExpressionOp, Named};
use crate::{Backend, Error, Result, RunReport, Session, SessionOptions};

pub use crate::documents::{
    About, Adsorption, AllowedRegion, Author, ChamberDevice, ChamberDeviceBox,
    ChamberDeviceCylinder, ChamberDeviceLattice, ChamberDevicePlane, ChamberDeviceSphere,
    CoatingPartners as MatrixPartners, Device, DishDevice, Distribution, EnvironmentFluid as Fluid,
    EnvironmentReservoir as Reservoir, EnvironmentSurface as Surface,
    EnvironmentSurfaceAdhesion as Adhesion, Founder, LayoutDevice, LayoutDeviceBox, Mechanics,
    MechanicsLoad, Medium, MediumInlet, ModelSpecFlowFeedback as FlowFeedback,
    ModelSpecUnitsTime as TimeUnit, NumericsContact as Contact,
    NumericsSignalsAdvection as SignalAdvection, NumericsSignalsSolver as SignalSolver, Port,
    PortSchedule, PortSide as Face, ReferenceQualifier as Qualifier,
    StrainCellAdhesion as CellAdhesion, StrainDivisionAxis as DivisionAxis, StrainJitter as Jitter,
    SubstrateDevice,
};

/// An expression. A comparison is 1 where it holds and 0 elsewhere, and a
/// condition holds where it is not zero.
#[derive(Clone, Debug, PartialEq)]
pub struct Expr(Expression);

fn operation(op: ExpressionOp, args: Vec<Expression>) -> Expr {
    Expr(Expression::Operation { op, args })
}

fn binary(op: ExpressionOp, first: impl Into<Expr>, second: impl Into<Expr>) -> Expr {
    operation(op, vec![first.into().0, second.into().0])
}

impl Expr {
    /// The expression as a document holds it.
    pub fn document(&self) -> &Expression {
        &self.0
    }

    pub fn into_document(self) -> Expression {
        self.0
    }

    pub fn to_the(&self, exponent: impl Into<Expr>) -> Expr {
        binary(ExpressionOp::Power, self, exponent)
    }

    pub fn less_than(&self, other: impl Into<Expr>) -> Expr {
        binary(ExpressionOp::Less, self, other)
    }

    pub fn at_most(&self, other: impl Into<Expr>) -> Expr {
        binary(ExpressionOp::LessEqual, self, other)
    }

    pub fn greater_than(&self, other: impl Into<Expr>) -> Expr {
        binary(ExpressionOp::Greater, self, other)
    }

    pub fn at_least(&self, other: impl Into<Expr>) -> Expr {
        binary(ExpressionOp::GreaterEqual, self, other)
    }

    pub fn equals(&self, other: impl Into<Expr>) -> Expr {
        binary(ExpressionOp::Equal, self, other)
    }

    /// One where the operands differ, and zero where they are equal.
    pub fn not_equals(&self, other: impl Into<Expr>) -> Expr {
        select(self.equals(other), 0.0, 1.0)
    }

    /// One where both are not zero. Both are always evaluated.
    pub fn and(&self, other: impl Into<Expr>) -> Expr {
        select(self, select(other, 1.0, 0.0), 0.0)
    }

    /// One where either is not zero. Both are always evaluated.
    pub fn or(&self, other: impl Into<Expr>) -> Expr {
        select(self, 1.0, select(other, 1.0, 0.0))
    }

    /// One where this is zero, and zero elsewhere.
    pub fn not(&self) -> Expr {
        select(self, 0.0, 1.0)
    }
}

impl From<Expression> for Expr {
    fn from(expression: Expression) -> Self {
        Self(expression)
    }
}

impl From<&Expr> for Expr {
    fn from(expression: &Expr) -> Self {
        expression.clone()
    }
}

impl From<f64> for Expr {
    fn from(value: f64) -> Self {
        Self(Expression::Constant(value))
    }
}

impl From<f32> for Expr {
    fn from(value: f32) -> Self {
        Self(Expression::Constant(f64::from(value)))
    }
}

impl From<i32> for Expr {
    fn from(value: i32) -> Self {
        Self(Expression::Constant(f64::from(value)))
    }
}

/// Declares a name that is an expression: a struct that holds the name, is
/// read as an [`Expr`], and has a function that makes it.
macro_rules! symbol {
    ($(#[$about:meta])* $type:ident, $make:ident, $variant:ident, $member:ident $(, $field:ident : $extra:ty)?) => {
        $(#[$about])*
        #[derive(Clone, Debug, PartialEq)]
        pub struct $type {
            name: String,
            expression: Expr,
            $($field: Option<$extra>,)?
        }

        impl $type {
            pub fn new(name: impl Into<String>) -> Self {
                let name = name.into();
                let expression = Expr(Expression::$variant { $member: name.clone() });
                Self { name, expression, $($field: None,)? }
            }

            pub fn name(&self) -> &str {
                &self.name
            }
        }

        impl Deref for $type {
            type Target = Expr;

            fn deref(&self) -> &Expr {
                &self.expression
            }
        }

        impl From<$type> for Expr {
            fn from(symbol: $type) -> Self {
                symbol.expression
            }
        }

        impl From<&$type> for Expr {
            fn from(symbol: &$type) -> Self {
                symbol.expression.clone()
            }
        }

        impl From<&$type> for String {
            fn from(symbol: &$type) -> Self {
                symbol.name.clone()
            }
        }

        $(#[$about])*
        pub fn $make(name: impl Into<String>) -> $type {
            $type::new(name)
        }
    };
}

symbol!(
    /// A diffusing quantity the environment's media carry, read where a cell
    /// is.
    Signal,
    signal,
    Signal,
    signal,
    coating: documents::Coating
);

impl Signal {
    /// New material coats the producer before entering the fluid.
    pub fn with_coating(
        mut self,
        density: f64,
        half_density: f64,
        decay_rate: f64,
        adsorption: Adsorption,
    ) -> Self {
        let material = self.coating.get_or_insert_default();
        material.density = density;
        material.half_density = half_density;
        material.decay_rate = Some(decay_rate);
        material.adsorption = adsorption;
        self
    }

    /// Include shell thickness in the adhesive range.
    pub fn with_coating_reach(mut self) -> Self {
        self.coating.get_or_insert_default().coating_reach = Some(true);
        self
    }

    /// Transfer contacting coating to the wall film, per unit time.
    pub fn with_deposition(mut self, rate: f64) -> Self {
        self.coating.get_or_insert_default().deposition_rate = (rate != 0.0).then_some(rate);
        self
    }

    /// Shed a fraction of a coating thicker than the threshold in µm.
    pub fn with_aggregation(mut self, shedding_thickness: f64, shedding_fraction: f64) -> Self {
        let material = self.coating.get_or_insert_default();
        material.shedding_thickness = Some(shedding_thickness);
        material.shedding_fraction = Some(shedding_fraction);
        material.aggregate_adsorption = None;
        self
    }

    /// Reversible surface exchange on free and wall-bound EPS fragments.
    pub fn with_aggregate_adsorption(mut self, adsorption: Adsorption) -> Self {
        self.coating.get_or_insert_default().aggregate_adsorption = Some(adsorption);
        self
    }

    /// Relative viscosity increase per unit mobile concentration.
    pub fn with_viscosity(mut self, coefficient: f64) -> Self {
        let material = self.coating.get_or_insert_default();
        material.relative_viscosity = None;
        material.viscosity_coefficient = Some(coefficient);
        self
    }

    /// Relative viscosity as a function of this signal's mobile concentration in µM.
    pub fn with_relative_viscosity(mut self, ratio: impl Into<Expr>) -> Self {
        let material = self.coating.get_or_insert_default();
        material.viscosity_coefficient = None;
        material.relative_viscosity = Some(ratio.into().0);
        self
    }

    /// Reversible deposition and mechanical links on solid walls.
    pub fn with_wall_adhesion(mut self, adhesion: Adhesion, adsorption: Adsorption) -> Self {
        let material = self.coating.get_or_insert_default();
        material.wall_adhesion = Some(adhesion);
        material.wall_adsorption = Some(adsorption);
        self
    }

    /// Mechanical links between cells carrying this material.
    pub fn with_cell_adhesion(mut self, adhesion: Adhesion, partners: MatrixPartners) -> Self {
        let material = self.coating.get_or_insert_default();
        material.cell_adhesion = Some(adhesion);
        material.partners = Some(partners);
        self
    }
}

// Only differing spellings need the engine's defaults and binary32 rounding.
fn coating_key(coating: &documents::Coating) -> Result<String> {
    let medium = Medium::default()
        .signal("eps")
        .diffusion(1.0)
        .coating(coating.clone());
    let environment = documents::Environment::default().media(vec![medium]);
    let document = documents::Model::default()
        .metadata(documents::Metadata::default().name("eps"))
        .spec(documents::ModelSpec::default().environment(environment));
    crate::normalize(&serde_json::to_string(&document).expect("a document is written as JSON"))
}

fn check_coating(
    name: &str,
    held: Option<&documents::Coating>,
    stated: &documents::Coating,
) -> Result<()> {
    if let Some(held) = held
        && (held == stated || coating_key(held)? == coating_key(stated)?)
    {
        return Ok(());
    }
    Err(Error::invalid_argument(&format!(
        "conflicting coating definitions for '{name}'"
    )))
}

symbol!(
    /// An intracellular concentration, which growth dilutes.
    Species,
    species,
    Species,
    species,
    cell_adhesion: CellAdhesion
);

impl Species {
    /// Attaches a homophilic adhesion law to this species on the CPU.
    pub fn with_cell_adhesion(mut self, rule: CellAdhesion) -> Self {
        self.cell_adhesion = Some(rule);
        self
    }
}
symbol!(
    /// A number each cell carries that only rules change.
    Property,
    property,
    Property,
    property
);

/// Gives a type that is read as an expression its arithmetic, with an
/// expression or a number on the other side.
macro_rules! arithmetic {
    ($($type:ty),*) => {$(
        arithmetic!(@binary $type, Add, add, Add);
        arithmetic!(@binary $type, Sub, sub, Subtract);
        arithmetic!(@binary $type, Mul, mul, Multiply);
        arithmetic!(@binary $type, Div, div, Divide);

        impl Neg for $type {
            type Output = Expr;

            fn neg(self) -> Expr {
                operation(ExpressionOp::Negate, vec![Expr::from(self).0])
            }
        }
    )*};
    (@binary $type:ty, $trait:ident, $method:ident, $op:ident) => {
        impl<Other: Into<Expr>> $trait<Other> for $type {
            type Output = Expr;

            fn $method(self, other: Other) -> Expr {
                binary(ExpressionOp::$op, self, other)
            }
        }

        impl $trait<$type> for f64 {
            type Output = Expr;

            fn $method(self, other: $type) -> Expr {
                binary(ExpressionOp::$op, self, other)
            }
        }
    };
}

arithmetic!(
    Expr, &Expr, Signal, &Signal, Species, &Species, Property, &Property
);

/// What a cell knows about itself.
pub mod cell {
    use super::{Expr, Expression, ExpressionCell};

    fn terminal(cell: ExpressionCell) -> Expr {
        Expr(Expression::Cell { cell })
    }

    pub fn x() -> Expr {
        terminal(ExpressionCell::X)
    }

    pub fn y() -> Expr {
        terminal(ExpressionCell::Y)
    }

    pub fn z() -> Expr {
        terminal(ExpressionCell::Z)
    }

    pub fn length() -> Expr {
        terminal(ExpressionCell::Length)
    }

    pub fn radius() -> Expr {
        terminal(ExpressionCell::Radius)
    }

    pub fn growth_rate() -> Expr {
        terminal(ExpressionCell::GrowthRate)
    }

    /// The index of the cell's strain among the model's strains.
    pub fn kind() -> Expr {
        terminal(ExpressionCell::Type)
    }

    pub fn volume() -> Expr {
        terminal(ExpressionCell::Volume)
    }

    pub fn surface_area() -> Expr {
        terminal(ExpressionCell::SurfaceArea)
    }

    /// The rate at which the cell's volume changes, which only the rates of
    /// a step can read.
    pub fn volume_change_rate() -> Expr {
        terminal(ExpressionCell::VolumeChangeRate)
    }
}

pub fn max(first: impl Into<Expr>, second: impl Into<Expr>) -> Expr {
    binary(ExpressionOp::Maximum, first, second)
}

pub fn min(first: impl Into<Expr>, second: impl Into<Expr>) -> Expr {
    binary(ExpressionOp::Minimum, first, second)
}

pub fn pow(base: impl Into<Expr>, exponent: impl Into<Expr>) -> Expr {
    binary(ExpressionOp::Power, base, exponent)
}

/// The natural exponential.
pub fn exp(operand: impl Into<Expr>) -> Expr {
    operation(ExpressionOp::Exponential, vec![operand.into().0])
}

/// The natural logarithm.
pub fn log(operand: impl Into<Expr>) -> Expr {
    operation(ExpressionOp::Logarithm, vec![operand.into().0])
}

pub fn abs(operand: impl Into<Expr>) -> Expr {
    let operand = operand.into();
    max(&operand, -&operand)
}

/// `when_true` where the condition is not zero, and `when_false` elsewhere.
pub fn select(
    condition: impl Into<Expr>,
    when_true: impl Into<Expr>,
    when_false: impl Into<Expr>,
) -> Expr {
    operation(
        ExpressionOp::Select,
        vec![condition.into().0, when_true.into().0, when_false.into().0],
    )
}

/// A Monod response to a signal: `rate` at saturation, and half of it where
/// the signal's level is `half`. A level below zero counts as zero.
pub fn monod(signal: &Signal, rate: f64, half: f64) -> Expr {
    let available = max(signal, 0.0);
    Expr::from(rate) * &available / (Expr::from(half) + &available)
}

/// The amount of a nutrient a cell takes up to grow: the rate at which its
/// volume changes, divided by the volume one unit of nutrient yields.
pub fn growth_yield(volume_per_unit: f64) -> Expr {
    cell::volume_change_rate() / volume_per_unit
}

/// A number is drawn as itself.
impl From<f64> for Distribution {
    fn from(value: f64) -> Self {
        constant(value)
    }
}

impl Distribution {
    /// A draw below the bound takes the bound.
    pub fn at_least(mut self, bound: f64) -> Self {
        match &mut self {
            Self::Constant(held) => held.minimum = Some(bound),
            Self::Uniform(held) => held.minimum = Some(bound),
            Self::Normal(held) => held.minimum = Some(bound),
        }
        self
    }

    /// A draw above the bound takes the bound.
    pub fn at_most(mut self, bound: f64) -> Self {
        match &mut self {
            Self::Constant(held) => held.maximum = Some(bound),
            Self::Uniform(held) => held.maximum = Some(bound),
            Self::Normal(held) => held.maximum = Some(bound),
        }
        self
    }
}

pub fn constant(value: f64) -> Distribution {
    documents::ConstantDistribution::default()
        .value(value)
        .into()
}

/// Evenly between the bounds.
pub fn uniform(lower: f64, upper: f64) -> Distribution {
    documents::UniformDistribution::default()
        .lower(lower)
        .upper(upper)
        .into()
}

/// Normally about the mean, with a standard deviation.
pub fn normal(mean: f64, deviation: f64) -> Distribution {
    documents::NormalDistribution::default()
        .mean(mean)
        .deviation(deviation)
        .into()
}

/// The factor each daughter takes of what its parent held: evenly between
/// the bounds.
pub fn noisy(lower: f64, upper: f64) -> Distribution {
    uniform(lower, upper)
}

/// What makes a cell of one strain become a cell of another.
#[derive(Clone, Debug, PartialEq)]
pub enum Trigger {
    /// At a rate, per unit time, for each neighbor the cell touches whose
    /// strain is listed. The rate falls in proportion to the gap between two
    /// cells, to nothing at the reach.
    Contact {
        neighbors: Vec<String>,
        rate: f64,
        reach: f64,
    },
    /// When the condition is not zero.
    Condition(Expr),
}

/// At `rate`, per unit time, for each neighbor the cell touches whose strain
/// is listed. The rate falls in proportion to the gap between two cells, to
/// nothing at `reach`. A neighbor is a strain or the name of one.
pub fn on_contact_with<Neighbor: Into<String>>(
    neighbors: impl IntoIterator<Item = Neighbor>,
    rate: f64,
    reach: f64,
) -> Trigger {
    Trigger::Contact {
        neighbors: neighbors.into_iter().map(Into::into).collect(),
        rate,
        reach,
    }
}

/// When the condition is not zero.
pub fn when(condition: impl Into<Expr>) -> Trigger {
    Trigger::Condition(condition.into())
}

/// Sets the value an entry of a named list has, in place when the name is
/// already there and at the end when it is new.
fn put<Value>(entries: &mut Option<Vec<Named<Value>>>, name: &str, value: Value) {
    let entries = entries.get_or_insert_default();
    match entries.iter_mut().find(|entry| entry.name == name) {
        Some(entry) => entry.value = value,
        None => entries.push(Named {
            name: name.into(),
            value,
        }),
    }
}

/// A species or a property, which a cell starts with a level of.
pub trait Carried {
    #[doc(hidden)]
    fn start(&self, rules: &mut documents::Strain, value: Distribution);
}

impl Carried for Species {
    fn start(&self, rules: &mut documents::Strain, value: Distribution) {
        put(&mut rules.initial_species, &self.name, value);
    }
}

impl Carried for Property {
    fn start(&self, rules: &mut documents::Strain, value: Distribution) {
        put(&mut rules.initial_properties, &self.name, value);
    }
}

/// A kind of cell and what it does. Each verb states one rule and returns
/// the strain, so that rules chain.
#[derive(Clone, Debug, PartialEq)]
pub struct Strain {
    rules: documents::Strain,
    // The document only holds names. Retain explicit declarations until model assembly.
    coatings: Vec<Named<documents::Coating>>,
}

pub fn strain(name: impl Into<String>) -> Strain {
    Strain::new(name)
}

impl From<&Strain> for String {
    fn from(strain: &Strain) -> Self {
        strain.rules.name.clone()
    }
}

impl Strain {
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            rules: documents::Strain::default().name(name),
            coatings: Vec::new(),
        }
    }

    pub fn name(&self) -> &str {
        &self.rules.name
    }

    /// The strain as a document holds it, with the rules stated so far.
    pub fn document(&self) -> &documents::Strain {
        &self.rules
    }

    /// Grows at this rate, per unit time, as a fraction of its biomass.
    pub fn grows(mut self, rate: impl Into<Expr>) -> Self {
        self.rules.growth = Some(rate.into().0);
        self
    }

    /// Makes a species at this rate. Growth dilutes it besides.
    pub fn expresses(mut self, species: &Species, rate: impl Into<Expr>) -> Self {
        put(&mut self.rules.expression, &species.name, rate.into().0);
        if let Some(rule) = &species.cell_adhesion {
            put(&mut self.rules.cell_adhesion, &species.name, rule.clone());
        } else if let Some(rules) = &mut self.rules.cell_adhesion {
            rules.retain(|entry| entry.name != species.name);
            if rules.is_empty() {
                self.rules.cell_adhesion = None;
            }
        }
        self
    }

    fn remember_coating(&mut self, signal: &Signal) {
        if let Some(coating) = &signal.coating {
            self.coatings
                .push(Named::new(signal.name(), coating.clone()));
        }
    }

    /// Adds this amount of a signal to the medium, per cell and unit time.
    pub fn secretes(mut self, signal: &Signal, rate: impl Into<Expr>) -> Self {
        self.remember_coating(signal);
        put(&mut self.rules.exchange, &signal.name, rate.into().0);
        self
    }

    /// Takes this amount of a signal from the medium, per cell and unit
    /// time.
    pub fn consumes(self, signal: &Signal, rate: impl Into<Expr>) -> Self {
        self.secretes(signal, -rate.into())
    }

    /// Removes a signal from the medium the cell's biomass sits in, at this
    /// rate per unit time and per unit of the signal.
    pub fn degrades(mut self, signal: &Signal, rate: impl Into<Expr>) -> Self {
        self.remember_coating(signal);
        put(&mut self.rules.degradation, &signal.name, rate.into().0);
        self
    }

    /// Holds a species at this value after every step, in place of a rate.
    pub fn reports(mut self, species: &Species, value: impl Into<Expr>) -> Self {
        put(&mut self.rules.assignment, &species.name, value.into().0);
        self
    }

    fn divides(
        mut self,
        length: Option<Distribution>,
        adds_length: bool,
        condition: Option<Expr>,
    ) -> Self {
        self.rules.division_length = length;
        self.rules.division_condition = condition.map(|condition| condition.0);
        self.rules.adds_length = Some(adds_length);
        self
    }

    /// Divides in two on reaching a length drawn afresh for every cell. The
    /// daughters are equal unless [`splitting_at`](Self::splitting_at) says
    /// otherwise. Each daughter's axis takes a small random turn, which
    /// [`with_jitter`](Self::with_jitter) sets.
    pub fn divides_at(self, length: impl Into<Distribution>) -> Self {
        self.divides(Some(length.into()), false, None)
    }

    /// Divides after growing by a length drawn afresh for every cell.
    pub fn divides_after_adding(self, length: impl Into<Distribution>) -> Self {
        self.divides(Some(length.into()), true, None)
    }

    /// Divides when the condition is not zero.
    pub fn divides_when(self, condition: impl Into<Expr>) -> Self {
        self.divides(None, false, Some(condition.into()))
    }

    /// Sets the small random turn a daughter's axis takes at division. A
    /// strain that states none turns in the x/y plane.
    pub fn with_jitter(mut self, jitter: Jitter) -> Self {
        self.rules.jitter = Some(jitter);
        self
    }

    /// Divides unevenly: the daughter at the parent's lower end takes a share,
    /// drawn afresh at every division, of the centerline the division
    /// leaves. Every draw has to lie strictly between zero and one.
    pub fn splitting_at(mut self, fraction: impl Into<Distribution>) -> Self {
        self.rules.division_fraction = Some(fraction.into());
        self
    }

    /// Gives each daughter a new axis, as a coccus divides in a new plane.
    pub fn reorienting(mut self, axis: DivisionAxis) -> Self {
        self.rules.division_axis = Some(axis);
        self
    }

    /// Each daughter takes the parent's level of these species times a draw.
    pub fn inheriting<'a>(
        mut self,
        species: impl IntoIterator<Item = &'a Species>,
        factor: impl Into<Distribution>,
    ) -> Self {
        let factor = factor.into();
        for entry in species {
            put(&mut self.rules.inheritance, &entry.name, factor.clone());
        }
        self
    }

    /// These properties are whole counts of things a cell copies before it
    /// divides: each is doubled and the copies are dealt at random.
    pub fn partitioning<'a>(mut self, counts: impl IntoIterator<Item = &'a Property>) -> Self {
        let group = counts.into_iter().map(|count| count.name.clone()).collect();
        self.rules.partitions.get_or_insert_default().push(group);
        self
    }

    /// Shares these counts out: each molecule goes to one daughter or the
    /// other at random, with the probability of that daughter's share of the
    /// biomass.
    pub fn sharing<'a>(mut self, counts: impl IntoIterator<Item = &'a Property>) -> Self {
        let shares = self.rules.shares.get_or_insert_default();
        for count in counts {
            if !shares.contains(&count.name) {
                shares.push(count.name.clone());
            }
        }
        self
    }

    /// A reaction among molecules that a cell holds in whole numbers: what one
    /// occurrence adds to each property that counts a kind, and its
    /// propensity, the probability per unit time that it happens next. One
    /// that would take a count below zero does not happen. Two molecules of
    /// one kind meet in `n (n - 1) / 2` ways.
    pub fn reacts(
        mut self,
        changes: impl IntoIterator<Item = Named<f64>>,
        propensity: impl Into<Expr>,
    ) -> Self {
        self.rules
            .reactions
            .get_or_insert_default()
            .push(documents::Reaction {
                changes: changes.into_iter().collect(),
                propensity: propensity.into().0,
            });
        self
    }

    /// A fixed founder is attached at one place along its length, drawn
    /// evenly. When a fixed cell divides, the daughter on that place's side of
    /// the split stays fixed and the other is released.
    pub fn anchoring(mut self) -> Self {
        self.rules.anchors = Some(true);
        self
    }

    /// Swims along its axis at this speed, in length per unit time, through
    /// fluid that nothing else disturbs. Friction and neighbors slow it, and
    /// a wall can stop it.
    pub fn swims(mut self, speed: impl Into<Expr>) -> Self {
        self.rules.swimming = Some(speed.into().0);
        self
    }

    /// Turns at once to a direction drawn from all directions alike, at this
    /// rate per unit time. A negative rate is none.
    pub fn tumbles(mut self, rate: impl Into<Expr>) -> Self {
        self.rules.tumbling = Some(rate.into().0);
        self.rules.tumbles_in_plane = None;
        self
    }

    /// Tumbles to a direction drawn in the x/y plane.
    pub fn tumbles_in_plane(mut self, rate: impl Into<Expr>) -> Self {
        self.rules.tumbling = Some(rate.into().0);
        self.rules.tumbles_in_plane = Some(true);
        self
    }

    /// Holds on to the cells of a strain that it touches, as through the
    /// polymers on their surfaces: it takes a pull of more than `force`, in
    /// pN, to part two of them. A strain may hold on to its own kind. Either
    /// strain of a pair states the force for both. The other strain is a
    /// strain or the name of one.
    pub fn sticks_to(mut self, other: impl Into<String>, force: f64) -> Self {
        put(&mut self.rules.cohesion, &other.into(), force);
        self
    }

    /// Grows as a chain: the daughters of a division stay joined end to end,
    /// until something pulls them apart with `strength`, in pN. A chain bends
    /// at its joints, where the caps of its cells press on each other.
    pub fn chains(mut self, strength: f64) -> Self {
        self.rules.joint_strength = Some(strength);
        self
    }

    /// Slows the diffusion of every signal where the cells are, as the signal
    /// has to go around them or through them. Inside a cell it diffuses at the
    /// share `inside` of its diffusivity in the medium, above zero and at
    /// most one.
    pub fn slows_diffusion(mut self, inside: f64) -> Self {
        self.rules.diffusion_inside = Some(inside);
        self
    }

    /// Sheds matrix, as a biofilm's cells shed the polymers they live in: round
    /// particles that are cells of the strain `matrix` and start where they touch
    /// the cell, anywhere on its surface. The rate is the biomass of matrix per
    /// unit time as a fraction of the cell's own. It takes nothing from the cell.
    pub fn sheds(mut self, matrix: impl Into<String>, rate: impl Into<Expr>) -> Self {
        put(&mut self.rules.shedding, &matrix.into(), rate.into().0);
        self
    }

    /// Leaves the model when the condition is not zero.
    pub fn dies_when(mut self, condition: impl Into<Expr>) -> Self {
        self.rules.death = Some(condition.into().0);
        self
    }

    /// Becomes a cell of another strain on a trigger. The other strain is a
    /// strain or the name of one.
    pub fn becomes(mut self, other: impl Into<String>, trigger: Trigger) -> Self {
        let transition = documents::Transition::default().target(other);
        let transition = match trigger {
            Trigger::Contact {
                neighbors,
                rate,
                reach,
            } => transition.neighbors(neighbors).rate(rate).reach(reach),
            Trigger::Condition(condition) => transition.condition(condition.0),
        };
        self.rules
            .transitions
            .get_or_insert_default()
            .push(transition);
        self
    }

    /// The radius of a founder that states none.
    pub fn with_radius(mut self, radius: f64) -> Self {
        self.rules.radius = Some(radius);
        self
    }

    /// The level of a species, or the value of a property, in a founder that
    /// states none.
    pub fn starting_with(mut self, symbol: &impl Carried, value: impl Into<Distribution>) -> Self {
        symbol.start(&mut self.rules, value.into());
        self
    }
}

/// A concentration that does not change.
impl From<f64> for MediumInlet {
    fn from(concentration: f64) -> Self {
        Self::default().initial(concentration)
    }
}

/// A baseline concentration that steps to `pulse` at `start` and back to the
/// baseline at `end`.
pub fn pulse(baseline: f64, pulse: f64, start: f64, end: f64) -> MediumInlet {
    MediumInlet::default()
        .initial(baseline)
        .times([start, end])
        .values([pulse, baseline])
}

/// Where the cells live: a device, the media that flow through it, and the
/// lattice its signals are solved on. Each verb returns the environment, so
/// that they chain. The default is open space with no device.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Environment {
    held: documents::Environment,
    coating_error: Option<Error>,
    spacing: Option<[f64; 3]>,
    signals: documents::NumericsSignals,
}

impl Environment {
    /// An environment of a device.
    pub fn of(device: impl Into<Device>) -> Self {
        Self {
            held: documents::Environment::default().device(device),
            ..Self::default()
        }
    }

    /// Repeating a signal replaces its transport settings and preserves its coating.
    pub fn carrying(mut self, signal: &Signal, medium: Medium) -> Self {
        let mut medium = medium.signal(signal.name());
        let media = self.held.media.get_or_insert_default();
        let previous = media.iter_mut().find(|held| held.signal == signal.name());
        let existing = previous.as_ref().and_then(|held| held.coating.as_ref());
        for coating in [existing, signal.coating.as_ref()].into_iter().flatten() {
            if let Some(stated) = &medium.coating {
                if let Err(error) = check_coating(signal.name(), Some(coating), stated) {
                    self.coating_error = Some(error);
                    break;
                }
            } else {
                medium.coating = Some(coating.clone());
            }
        }
        if let Some(held) = previous {
            *held = medium;
        } else {
            media.push(medium);
        }
        self
    }

    /// Cells for which the condition is not zero leave the model. A second
    /// condition adds to the first.
    pub fn removing_cells_where(mut self, condition: impl Into<Expr>) -> Self {
        let condition = condition.into();
        let removal = match self.held.removal.take() {
            Some(held) => Expr(held).or(condition),
            None => condition,
        };
        self.held.removal = Some(removal.0);
        self
    }

    /// The spacing of the signal lattice along x, y, and z.
    pub fn resolved_at(mut self, spacing: [f64; 3]) -> Self {
        self.spacing = Some(spacing);
        self
    }

    /// How a face's advective flux takes its concentration.
    pub fn advecting(mut self, scheme: SignalAdvection) -> Self {
        self.signals.advection = Some(scheme);
        self
    }

    /// The limits of the signal solve.
    pub fn solving(mut self, solver: SignalSolver) -> Self {
        self.signals.solver = Some(solver);
        self
    }

    /// The liquid the device carries: its viscosity in Pa·s.
    pub fn with_fluid(mut self, fluid: Fluid) -> Self {
        self.held.fluid = Some(fluid);
        self
    }

    /// What the device's walls are to a cell they press on: the friction, a
    /// force per unit speed, per unit of the cell's length, and per unit of
    /// the force a wall presses with.
    pub fn with_surface(mut self, surface: Surface) -> Self {
        self.held.surface = Some(surface);
        self
    }

    /// A reservoir that ports of the device may open onto. A reservoir of a
    /// name already held replaces it.
    pub fn with_reservoir(mut self, reservoir: Reservoir) -> Self {
        let reservoirs = self.held.reservoirs.get_or_insert_default();
        match reservoirs
            .iter_mut()
            .find(|held| held.name == reservoir.name)
        {
            Some(held) => *held = reservoir,
            None => reservoirs.push(reservoir),
        }
        self
    }

    /// Returns an error if the same signal was given conflicting coatings.
    pub fn try_document(&self) -> Result<&documents::Environment> {
        if let Some(error) = &self.coating_error {
            return Err(error.clone());
        }
        Ok(&self.held)
    }

    /// The environment as a document holds it. Panics on conflicting
    /// coatings. Use [`Self::try_document`] for fallible input.
    pub fn document(&self) -> &documents::Environment {
        self.try_document().expect("inconsistent EPS material")
    }

    /// States the numerical settings of the environment in a document's
    /// numerics.
    fn state_numerics(&self, numerics: &mut documents::Numerics) {
        if let Some(spacing) = self.spacing {
            numerics.lattice = Some(documents::NumericsLattice::default().spacing(spacing));
        }
        if self.signals != documents::NumericsSignals::default() {
            numerics.signals = Some(self.signals.clone());
        }
    }
}

/// Fluid drawn as boxes standing on a common floor at z = 0, such as a
/// window of a chip design, spanning 0 to `size[0]` in x and 0 to `size[1]`
/// in y.
pub fn layout(device: LayoutDevice) -> Environment {
    Environment::of(device)
}

/// A cylinder about the z axis that holds the cells inside it.
pub fn dish(device: DishDevice) -> Environment {
    Environment::of(device)
}

/// A floor at z = 0 with open space above it.
pub fn substrate(device: SubstrateDevice) -> Environment {
    Environment::of(device)
}

/// Walls stated one by one, around an optional lattice for signals.
pub fn chamber(device: ChamberDevice) -> Environment {
    Environment::of(device)
}

/// Elongation is unscaled up to the load's `free_load`, which is zero unless
/// stated, falls linearly, and stops at `stall_load`.
pub fn linear_load(stall_load: f64) -> MechanicsLoad {
    MechanicsLoad::default()
        .kind(documents::MechanicsLoadType::Linear)
        .free_load(0.0)
        .stall_load(stall_load)
}

/// Elongation is scaled by exp(-sensitivity × load).
pub fn exponential_load(sensitivity: f64) -> MechanicsLoad {
    MechanicsLoad::default()
        .kind(documents::MechanicsLoadType::Exponential)
        .sensitivity(sensitivity)
}

/// The resource name a title gives: its letters in lower case and its
/// digits, with each run of anything else as one hyphen, and at most 63
/// characters.
pub fn resource_name_from(title: &str) -> String {
    let mut name = String::new();
    for letter in title.chars() {
        if letter.is_ascii_alphanumeric() {
            name.push(letter.to_ascii_lowercase());
        } else if !name.is_empty() && !name.ends_with('-') {
            name.push('-');
        }
    }
    name.truncate(63);
    let name = name.trim_end_matches('-');
    if name.is_empty() {
        "model".into()
    } else {
        name.into()
    }
}

/// What a model, or a strain, signal, species, or property of it, is linked
/// to an outside resource as.
#[derive(Clone, Copy, Debug)]
pub enum Subject<'a> {
    Model,
    Strain(&'a Strain),
    Signal(&'a Signal),
    Species(&'a Species),
    Property(&'a Property),
}

/// What a run states beside its model, and how it is carried out. Each
/// method states the member of its name.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct RunOptions {
    name: Option<String>,
    spec: documents::RunSpec,
    overwrite: bool,
}

impl RunOptions {
    /// The run's resource name. Left out, the run is named as its model is.
    pub fn name(mut self, name: impl Into<String>) -> Self {
        self.name = Some(name.into());
        self
    }

    /// The seed of every random draw.
    pub fn seed(mut self, seed: u64) -> Self {
        self.spec.seed = Some(seed.to_string());
        self
    }

    /// The time step, in place of the model's.
    pub fn time_step(mut self, time_step: f64) -> Self {
        self.spec.time_step = Some(time_step);
        self
    }

    /// The run ends once it has taken this many steps.
    pub fn steps(mut self, steps: u64) -> Self {
        self.spec.stop.get_or_insert_default().steps = Some(steps);
        self
    }

    /// The run ends once the model holds this many cells.
    pub fn cell_count(mut self, cells: u64) -> Self {
        self.spec.stop.get_or_insert_default().cell_count = Some(cells);
        self
    }

    /// The backend and device the run names.
    pub fn backend(mut self, backend: Backend) -> Self {
        use documents::RunSpecBackendType as Kind;
        let (kind, device) = match backend {
            Backend::Cpu => (Kind::Cpu, 0),
            Backend::Metal { device } => (Kind::Metal, device),
            Backend::Cuda { device } => (Kind::Cuda, device),
        };
        self.spec.backend = Some(
            documents::RunSpecBackend::default()
                .kind(kind)
                .device_index(device),
        );
        self
    }

    /// Writes a checkpoint every this many steps, beside the last.
    pub fn checkpoint_every(mut self, steps: u64) -> Self {
        self.spec.checkpoint = Some(documents::RunSpecCheckpoint::default().every(steps));
        self
    }

    /// Where checkpoints go. A relative path is relative to the working
    /// directory when the run is taken by [`ModelBuilder::run`].
    pub fn output(mut self, path: impl Into<String>) -> Self {
        self.spec.output = Some(documents::RunSpecOutput::default().path(path));
        self
    }

    /// Cells the model holds before its storage grows.
    pub fn reserved_capacity(mut self, cells: u64) -> Self {
        self.spec.reserved_capacity = Some(cells);
        self
    }

    /// Replaces checkpoints that exist when the run is taken. Without it,
    /// they fail the run. It is no part of the run's document.
    pub fn overwrite(mut self, overwrite: bool) -> Self {
        self.overwrite = overwrite;
        self
    }
}

/// A model being stated. Each verb returns the builder, so that they chain,
/// and `document` and `run_document` give what has been stated so far.
#[derive(Clone, Debug, PartialEq)]
pub struct ModelBuilder {
    name: Option<String>,
    spec: documents::ModelSpec,
    coatings: Vec<Named<documents::Coating>>,
    environment: Option<Environment>,
    time_step: Option<f64>,
    contact: Option<Contact>,
    flow: documents::NumericsFlow,
    degradation: Option<u64>,
}

/// A model with a title, which is its name for people.
pub fn model(title: impl Into<String>) -> ModelBuilder {
    ModelBuilder::new(title)
}

impl ModelBuilder {
    /// `title` is the model's name for people.
    pub fn new(title: impl Into<String>) -> Self {
        Self {
            name: None,
            spec: documents::ModelSpec::default().title(title),
            coatings: Vec::new(),
            environment: None,
            time_step: None,
            contact: None,
            flow: documents::NumericsFlow::default(),
            degradation: None,
        }
    }

    /// The cells live in this environment.
    pub fn inside(mut self, environment: Environment) -> Self {
        self.environment = Some(environment);
        self
    }

    /// The model starts with these cells of a strain. Strains are numbered
    /// in the order they are inoculated.
    pub fn inoculate(
        mut self,
        strain: &Strain,
        founders: impl IntoIterator<Item = Founder>,
    ) -> Self {
        let held = strain
            .rules
            .clone()
            .founders(founders.into_iter().collect::<Vec<_>>());
        self.spec.strains.get_or_insert_default().push(held);
        self.coatings.extend_from_slice(&strain.coatings);
        self
    }

    /// How cells push on each other and on walls.
    pub fn mechanics(mut self, mechanics: Mechanics) -> Self {
        self.spec.mechanics = Some(mechanics);
        self
    }

    /// Cells grow and divide without pushing on anything.
    pub fn without_mechanics(mut self) -> Self {
        self.spec.mechanics = Some(Mechanics::default().enabled(false));
        self
    }

    /// The limits of the contact solve.
    pub fn contact(mut self, contact: Contact) -> Self {
        self.contact = Some(contact);
        self
    }

    /// The flow is solved again around the colony every this many steps,
    /// with the colony resisting it as `feedback` states.
    pub fn resolving_flow_every(mut self, steps: u64, feedback: FlowFeedback) -> Self {
        self.flow.resolve_interval = Some(steps);
        self.spec.flow_feedback = Some(feedback);
        self
    }

    /// The limits of the flow solve.
    pub fn solving_flow_to(mut self, tolerance: f64, max_iterations: u32) -> Self {
        self.flow.tolerance = Some(tolerance);
        self.flow.max_iterations = Some(max_iterations);
        self
    }

    /// What the cells degrade, and how they slow diffusion, is refreshed every this many steps, with each
    /// cell's biomass spread over a radius.
    pub fn refreshing_degradation_every(mut self, steps: u64, averaging_radius: f64) -> Self {
        self.degradation = Some(steps);
        self.spec.degradation =
            Some(documents::ModelSpecDegradation::default().averaging_radius(averaging_radius));
        self
    }

    /// The time step the model is meant to be advanced by.
    pub fn stepping_by(mut self, time_step: f64) -> Self {
        self.time_step = Some(time_step);
        self
    }

    /// The model's resource name: lower-case letters, digits, hyphens, and
    /// dots. Left out, the title gives it.
    pub fn resource_name(mut self, name: impl Into<String>) -> Self {
        self.name = Some(name.into());
        self
    }

    pub fn describing(mut self, description: impl Into<String>) -> Self {
        self.spec.description = Some(description.into());
        self
    }

    /// The physical duration of one unit of model time.
    pub fn time_unit(mut self, unit: TimeUnit) -> Self {
        self.spec.units = Some(documents::ModelSpecUnits::default().time(unit));
        self
    }

    /// Who made the model and under what terms.
    pub fn about(mut self, about: About) -> Self {
        self.spec.about = Some(about);
        self
    }

    /// Links the model, or a strain, signal, species, or property of it, to
    /// an outside resource.
    pub fn reference(
        mut self,
        subject: Subject<'_>,
        qualifier: Qualifier,
        resource: impl Into<String>,
    ) -> Self {
        use documents::ReferenceSubjectType as Kind;
        let (kind, name) = match subject {
            Subject::Model => (Kind::Model, None),
            Subject::Strain(strain) => (Kind::Strain, Some(strain.name())),
            Subject::Signal(signal) => (Kind::Signal, Some(signal.name())),
            Subject::Species(species) => (Kind::Species, Some(species.name())),
            Subject::Property(property) => (Kind::Property, Some(property.name())),
        };
        self.spec
            .references
            .get_or_insert_default()
            .push(documents::Reference {
                subject: documents::ReferenceSubject {
                    kind,
                    name: name.map(str::to_owned),
                },
                qualifier,
                resource: resource.into(),
            });
        self
    }

    fn metadata(&self) -> documents::Metadata {
        let title = self.spec.title.as_deref().unwrap_or_default();
        documents::Metadata::default().name(
            self.name
                .clone()
                .unwrap_or_else(|| resource_name_from(title)),
        )
    }

    fn spec(&self) -> Result<documents::ModelSpec> {
        let mut spec = self.spec.clone();
        let mut numerics = documents::Numerics::default();
        if let Some(environment) = &self.environment {
            spec.environment = Some(environment.try_document()?.clone());
            environment.state_numerics(&mut numerics);
        }
        let media = spec
            .environment
            .as_ref()
            .and_then(|env| env.media.as_deref())
            .unwrap_or_default();
        for coating in &self.coatings {
            let held = media
                .iter()
                .find(|m| m.signal == coating.name)
                .and_then(|m| m.coating.as_ref());
            check_coating(&coating.name, held, &coating.value)?;
        }
        numerics.time_step = self.time_step;
        numerics.contact = self.contact.clone();
        if self.flow != documents::NumericsFlow::default() {
            let flow = numerics.flow.get_or_insert_default();
            flow.resolve_interval = self.flow.resolve_interval;
            flow.tolerance = self.flow.tolerance;
            flow.max_iterations = self.flow.max_iterations;
        }
        if let Some(interval) = self.degradation {
            numerics.degradation =
                Some(documents::NumericsDegradation::default().interval(interval));
        }
        if numerics != documents::Numerics::default() {
            spec.numerics = Some(numerics);
        }
        Ok(spec)
    }

    /// Returns an error if explicit coatings disagree with the medium.
    pub fn try_document(&self) -> Result<documents::Model> {
        Ok(documents::Model::default()
            .metadata(self.metadata())
            .spec(self.spec()?))
    }

    /// The `Model` document of what has been stated. It holds only the
    /// members that were stated: [`normalize`](crate::normalize) writes out
    /// the rest, and [`validate`](crate::validate) says what stops the model
    /// from being run. Panics on conflicting coatings. Use [`Self::try_document`]
    /// for fallible input.
    pub fn document(&self) -> documents::Model {
        self.try_document().expect("inconsistent EPS material")
    }

    /// A `Run` document that holds the model inline. Panics on conflicting
    /// coatings. Use [`Self::try_run_document`] for fallible input.
    pub fn run_document(&self, options: &RunOptions) -> documents::Run {
        self.try_run_document(options)
            .expect("inconsistent EPS material")
    }

    /// Returns an error if explicit coatings disagree with the medium.
    pub fn try_run_document(&self, options: &RunOptions) -> Result<documents::Run> {
        let metadata = self.metadata();
        let name = options.name.clone().or_else(|| metadata.name.clone());
        let spec = options.spec.clone().model(
            documents::RunSpecModel::default()
                .metadata(metadata)
                .spec(self.spec()?),
        );
        Ok(documents::Run {
            metadata: documents::Metadata { name },
            spec,
            ..Default::default()
        })
    }

    /// A session of the run, at step zero, on the backend the run names.
    pub fn session(&self, options: &RunOptions) -> Result<Session> {
        let document = serde_json::to_string(&self.try_run_document(options)?)
            .expect("a document is written as JSON");
        Session::create(&document, &SessionOptions::default())
    }

    /// Runs the model to the end the options state, writing the checkpoints
    /// they state, and gives where the run arrived. A relative output path
    /// is relative to the working directory.
    ///
    /// The call returns when the run ends. To end a run from another thread,
    /// make a [`session`](Self::session), take its
    /// [`interrupter`](Session::interrupter), and call [`Session::run`].
    pub fn run(&self, options: &RunOptions) -> Result<RunReport> {
        self.session(options)?.run(options.overwrite)
    }
}
