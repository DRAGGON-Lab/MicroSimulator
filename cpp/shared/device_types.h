// Structures passed between the host and the Metal shaders.
//
// This file is written in the subset common to C++ and the Metal Shading
// Language. core/device_types.hpp includes it for the host, with uint, ulong,
// float4, and uint4 defined to match the shader types, and the Metal build
// concatenates it ahead of every shader source, so each layout has one
// definition.

struct RateInstruction {
  uint operation;
  uint first;
  uint second;
  uint third;
  float value;
};

// What a set of contact multipliers does to one cell: its velocity with the
// elongation rate in w, and its angular velocity with the axial load in w.
struct ContactResponse {
  float4 linear_length;
  float4 rotation;
};

// One row of the contact dynamics solve. The w components carry the row's
// scalars.
#define MS_ROW_NORMAL 0u
#define MS_ROW_LINK 1u
struct ContactRowData {
  // Force on the first cell per unit multiplier; w is its length lever.
  float4 first_linear;
  // Torque on the first cell per unit multiplier; w is the row offset.
  float4 first_angular;
  // Force on the second cell per unit multiplier; w is its length lever.
  float4 second_linear;
  // Torque on the second cell per unit multiplier; w is the row compliance.
  float4 second_angular;
  uint first_slot;
  uint second_slot;
  // The bounds of the row's multiplier. A contact pushes and never pulls, so
  // its multiplier lies between zero and infinity.
  float lower;
  float upper;
  uint kind;
  // Index of the first of the three rows for a pole, when kind is MS_ROW_LINK.
  uint block;
  // Reference displacement for the residual, on the first row of a link.
  float link_scale;
  // The share of a full contact's force that a contact pushes with.
  float weight;
};

// A group of links that hold one pole of a cell to a surface, or a joint of a
// chain, which holds the tip at the positive end of a cell's axis to the tip
// at the negative end of the next cell's.
struct ContactLinkData {
  // Where the links hold the end of the cell's centerline. A joint has none.
  float4 point;
  uint slot;
  // Minus one for the pole at the negative end of the cell's axis, one for
  // the pole at its positive end. One for a joint.
  float pole;
  // The stretch per unit of tension, and the most tension the group
  // carries in any direction, negated.
  float compliance;
  float lower;
  // The next cell of the chain, or MS_STEP_NO_SECOND for links.
  uint next;
  uint padding[3];
};

struct ContactBodyData {
  // Cell axis; w is the translational mobility across the axis.
  float4 axis_mobility;
  // Transverse and axial rotational mobility, the nominal elongation rate,
  // and what the translational mobility along the axis adds to that across
  // it.
  float4 rates;
  // Velocity and angular velocity the cell has without contact. The w of
  // the first is how fast the cell's length yields per unit of its axial
  // load, and the w of the second the load its compression holds as the
  // substep begins.
  float4 drift_linear;
  float4 drift_angular;
};

struct ContactSolveData {
  float dt;
  float tolerance;
  uint law;
  float sensitivity;
  float free_load;
  float stall_load;
  uint row_count;
  uint body_count;
  // The largest residual that a solve may end at because rounding keeps it
  // from its tolerance.
  float floor_limit;
  uint padding[3];
};

// Progress of the projected-gradient iteration, kept on the device so that a
// batch of steps runs without returning to the host.
// How a step of the contact solve moves from where it stands: the length of
// the projected step, how far past it the multipliers carry on along their
// last change, and which sums the rows report.
struct ContactSolveMove {
  float length;
  float extrapolation;
  uint report;
  uint padding;
};

struct ContactSolveState {
  float step_length;
  float residual;
  uint iterations;
  uint done;
  // The acceleration's momentum, and the extrapolation it gives the next step.
  float momentum;
  float extrapolation;
  // The largest curvature of the contact energy the steps have met.
  float curvature;
  // The residual that rounding leaves a unit multiplier with, and the one it
  // leaves the multipliers with. No solve reaches a smaller one.
  float roundoff;
  float floor;
  // Which sums the rows report in the next step.
  uint report;
  uint padding0;
  uint padding1;
};

struct ExternalConstraint {
  ulong id;
  uint kind;
  uint allowed_region;
  float4 geometry;
  float4 parameters;
};

struct GridShape {
  uint x;
  uint y;
  uint z;
  uint sites;
};

// What a cell rule evaluation reads beside its buffers. The grid fields
// describe the lattice the signals are sampled on.
struct CellRuleData {
  GridShape shape;
  float4 origin;
  float4 spacing;
  uint cell_count;
  uint species_count;
  uint signal_count;
  uint property_count;
  uint instruction_count;
  uint output_count;
  uint padding0;
  uint padding1;
};

// What a step of reactions reads beside the cell rules of its propensities:
// its length, and the first instruction whose value a reaction may change.
struct ReactionData {
  float dt;
  uint first_changing;
  uint padding0;
  uint padding1;
};

// What one occurrence of a reaction adds to a property.
struct CountChange {
  uint property;
  float amount;
};

// The time left of a cell's step, and the random words it has used.
struct ReactionProgress {
  float left;
  uint words;
};

// What a launch of the reactions reports. A cell plays at most
// MS_REACTIONS_PER_LAUNCH reactions in one launch, so that no launch holds
// the device for long.
#define MS_REACTION_NOT_FINITE 1u
#define MS_REACTION_TOO_MANY 2u
#define MS_REACTION_TOO_LARGE 4u
#define MS_REACTION_UNFINISHED 8u
#define MS_REACTIONS_PER_LAUNCH 256u

struct FlowGridParameters {
  uint4 dimensions;
  float4 spacing;
  float4 inverse_spacing_squared;
  uint4 face_offsets;
  uint4 face_counts;
  uint site_count;
  uint total_face_count;
  uint padding0;
  uint padding1;
};

// One level of a hierarchy that preconditions a seven-point operator of a
// resolved block system: its lattice, which axes the next level halves and
// the shift of an index before it is halved, and that level's lattice.
struct PressureLevelData {
  uint4 dimensions;
  uint4 halved;
  uint4 shift;
  uint4 coarse_dimensions;
  uint site_count;
  float weight;
  uint padding0;
  uint padding1;
};

// 1 / spacing^2 per axis as a double-word value.
struct DepthFlowScales {
  float4 inverse_square_high;
  float4 inverse_square_low;
};

// The lattice and kernel of a biomass deposit. A cell spreads its biomass
// over the sites of a box about its center, by the integrals over each site
// of a separable tent of radius `origin.w`.
struct DepositGrid {
  // Site counts along x, y, and z; w is the site count.
  uint4 shape;
  // Lower corner of the first site's center; w is the tent radius.
  float4 origin;
  // Site spacing; w is the volume of one site.
  float4 spacing;
  // The largest box extent along x, y, and z; w is the weights each cell
  // holds, their product.
  uint4 box;
  uint cell_count;
  uint channel_count;
  uint has_obstacles;
  // The fields each cell samples with the weights it deposits with.
  uint sample_count;
};

// The sites one cell deposits over: the box from `lower` spanning `extent`.
// lower.w is one when the cell lies inside the grid and zero when it lies
// outside and deposits nothing; extent.w is the box's site count.
struct DepositBox {
  uint4 lower;
  uint4 extent;
};

// What external contact detection reads besides the cells and constraints.
// Pairs are cell * constraint_count + constraint.
struct ExternalContactData {
  uint cell_count;
  uint constraint_count;
  // One when a cell inside a box or cylinder makes a row for every face an
  // endpoint is near, and zero when it makes one for the nearest face.
  uint every_face;
  uint padding0;
  float activation_margin;
  float degeneracy_epsilon;
  float padding1;
  float padding2;
};

// One contact between a cell and a constraint: the point on the cell's
// surface with the separation in w, the normal out of the constraint with the
// contact's weight in w, the cell's slot, the constraint's index among the constraints in ascending
// id order, and the location on the rod.
struct ExternalContactRecord {
  float4 point;
  float4 normal;
  uint cell;
  uint constraint;
  uint location;
  uint padding;
};

// The cells of a contact detection between cells and its parameters.
// `bucket_count` is a power of two. Kernels write no candidate or contact
// past its capacity.
struct CellContactData {
  uint cell_count;
  uint bucket_count;
  uint candidate_capacity;
  uint contact_capacity;
  float activation_margin;
  float parallel_sine_threshold;
  float degeneracy_epsilon;
  float padding0;
};

// One contact between two cells: the point on the first cell's surface with
// the separation in w, the unit normal from the first cell to the second with
// the share of a full contact's force that it pushes with in w,
// the two slots, the contact's ordinal among the pair's contact points, and the
// gap between the two cells where they come nearest.
struct CellContactRecord {
  float4 point;
  float4 normal;
  uint first;
  uint second;
  uint ordinal;
  float gap;
};

// A contact a substep's rows are made from: the point on the first cell's
// surface with the separation in w, the unit normal with the contact's weight
// in w, the first cell's
// slot, the second cell's slot or 0xffffffff for a wall, and the partner that
// identifies the contact from one substep to the next, the second slot or the
// constraint id, as two words.
struct ContactTouch {
  float4 point;
  float4 normal;
  uint first;
  uint second;
  uint partner_low;
  uint partner_high;
};

// The lattice and velocity field that flow drift samples, and the step it
// takes. Faces are stored as SignalGridVelocityField stores them.
struct FlowDriftData {
  // Site counts along x, y, and z; w is one when the grid has obstacles.
  uint4 shape;
  // The first site's center and the site spacing; w is unused.
  float4 origin;
  float4 spacing;
  float dt;
  uint padding0;
  uint padding1;
  uint padding2;
};

// Progress of a batch of implicit signal sweeps, kept on the device so that a
// batch runs without returning to the host. Sweeps after the one that
// finishes the solve do nothing.
struct SignalSweepState {
  uint done;
  uint iterations;
  float residual_rms;
  uint invalid;
};
