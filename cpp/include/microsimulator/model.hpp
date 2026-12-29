#pragma once

#include <atomic>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "microsimulator/atomic_file.hpp"
#include "microsimulator/backend.hpp"
#include "microsimulator/checkpoint.hpp"
#include "microsimulator/contact_graph.hpp"
#include "microsimulator/environment.hpp"
#include "microsimulator/json.hpp"
#include "microsimulator/strain.hpp"

namespace microsimulator {

namespace detail {
struct ModelAccess;
}

// A cell a model starts with.
struct Founder {
  Vec3 position{};
  Vec3 direction{1.0F, 0.0F, 0.0F};
  float length{3.5F};
  // Zero stands for the strain's radius.
  float radius{0.0F};
  // A fixed cell grows and exchanges but mechanics does not move it.
  bool fixed{false};
  // Levels this founder starts with, in place of its strain's.
  std::vector<std::pair<Species, float>> species;
  std::vector<std::pair<Property, float>> properties;
};

// Elongation is unscaled up to `free_load`, falls linearly, and stops at
// `stall_load`.
[[nodiscard]] GrowthLoadResponse linear_load(float stall_load, float free_load = 0.0F);
// Elongation is scaled by exp(-sensitivity * load).
[[nodiscard]] GrowthLoadResponse exponential_load(float sensitivity);

// How cells push on each other and on the walls while they grow. Loads are
// forces in pN. The device's fluid and the surfaces a cell touches resist its
// motion, as the environment states them.
struct Mechanics {
  float contact_stiffness{1.0e4F};
  float wall_stiffness{2.0e4F};
  // The stiffness of a cell's length, in pN. A cell under a steady axial load F
  // comes to its length at rest divided by 1 + F over this.
  float axial_stiffness{1.0e6F};
  float overlap_tolerance{1.0e-3F};
  std::uint32_t max_iterations{20000};
  // How a cell's elongation responds to the axial load its contacts put on it.
  GrowthLoadResponse load{};
};

// How the colony feeds back on the device's flow each time it is re-solved.
struct FlowFeedback {
  // The radius each cell's drag and force are spread over, in length units.
  float averaging_radius{4.0F};
  // How crowding raises the fluid's drag on a cell: a sphere's by the factor
  // 1 + hindrance f / (1 - f)^3 at the volume fraction f of cells around it.
  // Ten is the drag on one sphere of a packed bed over that on a sphere
  // alone, by the Kozeny-Carman relation. A rod takes the addition on the
  // sphere of its own volume, raised along its axis and across it as beds of
  // rods raise it. Zero leaves crowding out.
  float hindrance{10.0F};
  // The volume fraction the crowding factor is capped at.
  float max_volume_fraction{0.9F};
  // The flow is solved again once what the cells exert on it has changed by
  // this share since it was last solved. Zero solves it only at the
  // interval.
  float coupling_tolerance{0.0F};
};

struct RunOptions {
  std::uint64_t steps{0};
  float dt{0.0F};
  // Where the final checkpoint goes. Empty writes none.
  std::filesystem::path output{};
  // Writes a checkpoint beside the output every this many steps. Zero
  // writes none.
  std::uint64_t checkpoint_every{0};
  // Stops once the model holds this many cells.
  std::optional<std::uint64_t> until_cells{};
  bool overwrite{false};
  // Writes a line of progress to the standard error stream every this many
  // steps and at the last one. Zero writes none.
  std::uint64_t report_every{0};
  // Recorded in every checkpoint the run writes.
  JsonValue provenance{JsonValue::object({})};
  // Ends the run before its next step once it holds true. The final
  // checkpoint is still written. Null never ends the run.
  const std::atomic<bool>* interrupt{nullptr};
};

// What whoever starts a run gives in place of what its document states, and
// beside it.
struct RunOverrides {
  std::optional<std::uint64_t> steps;
  std::optional<float> dt;
  // Where the final checkpoint goes. Empty takes the run's output.
  std::filesystem::path output{};
  std::optional<std::uint64_t> checkpoint_every;
  std::optional<std::uint64_t> until_cells;
  bool overwrite{false};
  std::uint64_t report_every{0};
  JsonValue provenance{JsonValue::object({})};
};

enum class StopReason : std::uint8_t { step_limit, cell_count, interrupted };

struct RunReport {
  std::uint64_t completed_steps{0};
  StopReason stop_reason{StopReason::step_limit};
  double time{0.0};
  std::size_t cell_count{0};
  std::filesystem::path output;
  std::vector<std::filesystem::path> periodic_checkpoints;
};

// What the last step did.
struct StepReport {
  std::size_t divisions{0};
  std::size_t removals{0};
  std::size_t transitions{0};
  // The cells whose centers the step left inside a wall that blocks signals.
  // Such a cell reads and exchanges less than one in open fluid, and nothing
  // where its center lies its own radius deep.
  std::size_t cells_in_walls{0};
  bool flow_resolved{false};
  // The sum of the forces the fluid exerted on the cells over the step's
  // last contact substep, in pN. Zero for a model without mechanics.
  Vec3 fluid_force{};
  // How far the force the fluid received in the last solve of the flow is
  // from the opposite of the force it exerted on the cells, as a share of
  // that force. It falls toward zero as the cells and the flow settle.
  float flow_coupling_residual{0.0F};
  // What the device's flow carries through each port of a layout, in the
  // order of its ports, after the flow was last solved by this model.
  // Pressures are in Pa. Empty for a device without ports and for a model
  // restored from a checkpoint, until its flow is next solved.
  std::vector<FlowPortState> ports;
  // The concentration of every signal in each reservoir of the environment
  // after the step, in the order of its reservoirs and signals.
  std::vector<std::vector<float>> reservoirs;
  // By cell slot over the final accepted contact substep. Loads are in pN.
  // The rate is the specific rate of rest-length growth permitted by the
  // load law, excluding elastic compression or recovery. Empty before a
  // positive-duration step with mechanics, including after a reload.
  std::vector<float> axial_loads;
  std::vector<float> loaded_growth_rates;
  std::optional<ContactDynamicsReport> contacts;
  std::optional<SignalSolveReport> signals;
};

// One cell of a model, as a view that is valid until the model next changes.
class CellRef {
 public:
  [[nodiscard]] CellId id() const noexcept;
  [[nodiscard]] Slot slot() const noexcept {
    return slot_;
  }
  [[nodiscard]] Vec3 position() const noexcept;
  [[nodiscard]] Vec3 direction() const noexcept;
  [[nodiscard]] float length() const noexcept;
  [[nodiscard]] float radius() const noexcept;
  [[nodiscard]] float growth_rate() const noexcept;
  [[nodiscard]] bool fixed() const noexcept;
  [[nodiscard]] const std::string& strain() const;
  [[nodiscard]] float operator[](const Species& species) const;
  [[nodiscard]] float operator[](const Property& property) const;

 private:
  friend class CellRange;
  CellRef(const class Model* model, Slot slot) : model_(model), slot_(slot) {
  }
  const class Model* model_;
  Slot slot_;
};

// The cells of a model, in slot order.
class CellRange {
 public:
  class Iterator {
   public:
    [[nodiscard]] CellRef operator*() const {
      return {model_, slot_};
    }
    Iterator& operator++() {
      ++slot_;
      return *this;
    }
    [[nodiscard]] bool operator!=(const Iterator& other) const {
      return slot_ != other.slot_;
    }

   private:
    friend class CellRange;
    Iterator(const class Model* model, Slot slot) : model_(model), slot_(slot) {
    }
    const class Model* model_;
    Slot slot_;
  };

  [[nodiscard]] Iterator begin() const {
    return {model_, 0};
  }
  [[nodiscard]] Iterator end() const {
    return {model_, static_cast<Slot>(size_)};
  }
  [[nodiscard]] std::size_t size() const noexcept {
    return size_;
  }
  [[nodiscard]] CellRef operator[](std::size_t slot) const {
    return {model_, static_cast<Slot>(slot)};
  }

 private:
  friend class Model;
  CellRange(const class Model* model, std::size_t size) : model_(model), size_(size) {
  }
  const class Model* model_;
  std::size_t size_;
};

// One signal's concentration over the lattice, valid until the model next
// changes.
class FieldView {
 public:
  [[nodiscard]] float operator()(std::uint32_t x, std::uint32_t y, std::uint32_t z) const;
  [[nodiscard]] GridShape shape() const noexcept {
    return shape_;
  }
  // The values site by site: x outermost, then y, then z.
  [[nodiscard]] std::span<const float> data() const noexcept {
    return data_;
  }

 private:
  friend class Model;
  FieldView(GridShape shape, std::span<const float> data) : shape_(shape), data_(data) {
  }
  GridShape shape_;
  std::span<const float> data_;
};

// The physical duration of one unit of model time.
enum class TimeUnit : std::uint8_t { second, minute, hour };

// The seconds one unit of model time lasts.
[[nodiscard]] double seconds_per(TimeUnit unit) noexcept;

// What a reference says something about.
enum class ReferenceSubject : std::uint8_t { model, strain, signal, species, property };

// A link from part of a model to an outside resource, such as an ontology
// term or a genetic design. It never changes what the model computes.
struct ModelReference {
  ReferenceSubject subject{ReferenceSubject::model};
  // The name of the strain, signal, species, or property. Empty for the model.
  std::string name;
  // A BioModels qualifier, such as "bqbiol:isVersionOf".
  std::string qualifier;
  // An absolute URI.
  std::string resource;

  [[nodiscard]] bool operator==(const ModelReference&) const = default;
};

// Everything a model is declared from. A checkpoint records it, so a saved
// model resumes with no other source.
struct ModelDefinition {
  // The model's title.
  std::string name;
  std::uint64_t seed{0};
  Environment environment;
  std::vector<Strain> strains;
  // The founders of each strain, in the order of `strains`.
  std::vector<std::vector<Founder>> founders;
  std::optional<Mechanics> mechanics{Mechanics{}};
  // Zero leaves the flow as it was first solved.
  std::uint64_t flow_resolve_interval{0};
  FlowFeedback flow_feedback{};
  // The relative tolerance and the iteration limit of every flow solve.
  float flow_tolerance{1.0e-6F};
  std::uint32_t flow_max_iterations{50'000};
  // Refreshes what the cells degrade every this many steps.
  std::uint64_t degradation_interval{1};
  float degradation_radius{4.0F};
  std::size_t reserved_capacity{0};
  // The time step the model is meant to be advanced by.
  std::optional<float> time_step;

  // What a model document says about the model besides what it computes.
  std::string resource_name;
  std::string description;
  // What one unit of model time lasts. Rates, speeds, and time steps are per
  // this unit.
  TimeUnit time_unit{TimeUnit::minute};
  // Authors, license, citations, and dates, as the `about` member of a model
  // document.
  JsonValue about{JsonValue::object({})};
  std::vector<ModelReference> references;
  // Extension data, keyed by extension name and kept as written.
  JsonValue extensions{JsonValue::object({})};
  // Extensions a reader must implement to run the model. This engine
  // implements none, so it builds no model that names one.
  std::vector<std::string> extensions_required;
};

// When a run ends: at the first of these it reaches.
struct StopRule {
  std::optional<std::uint64_t> steps;
  std::optional<std::uint64_t> cell_count;

  [[nodiscard]] bool operator==(const StopRule&) const = default;
};

// One execution of a model, as a run document states it.
struct RunDefinition {
  std::string resource_name;
  ModelDefinition model;
  std::uint64_t seed{0};
  // Overrides the model's time step.
  std::optional<float> time_step;
  StopRule stop;
  Backend backend{};
  // Writes a checkpoint every this many steps. Zero writes only the last.
  std::uint64_t checkpoint_every{0};
  // Where checkpoints go, as written. Empty states none.
  std::string output;
  // Cells the model holds before its storage grows.
  std::size_t reserved_capacity{0};
};

// Something that keeps a document from being run.
struct DocumentIssue {
  // The JSONPath of the member at fault.
  std::string path;
  std::string message;

  [[nodiscard]] bool operator==(const DocumentIssue&) const = default;
};

// Raised when a model is not known to be well posed: to have one solution from
// every start, which depends continuously on it. The path of each issue is one
// from the model's spec.
class IllPosedModelError : public ModelError {
 public:
  explicit IllPosedModelError(std::vector<DocumentIssue> issues);

  [[nodiscard]] const std::vector<DocumentIssue>& issues() const noexcept {
    return issues_;
  }

 private:
  std::vector<DocumentIssue> issues_;
};

class Model;

// Assembles a model. Each verb returns the builder, and `build` checks the
// whole declaration and returns a model ready to run.
class ModelBuilder {
 public:
  explicit ModelBuilder(std::string name);

  // The backend and device the model runs on.
  ModelBuilder& on(Backend backend);
  // The seed of every random draw the model makes.
  ModelBuilder& seed(std::uint64_t seed);
  // Where the cells live.
  ModelBuilder& inside(Environment environment);
  // Adds a strain and the cells of it the model starts with.
  ModelBuilder& inoculate(const Strain& strain, std::vector<Founder> founders = {});
  ModelBuilder& mechanics(Mechanics mechanics);
  // Cells grow and divide without pushing on anything.
  ModelBuilder& without_mechanics();
  // Re-solves the device's flow around the colony every `steps` steps.
  ModelBuilder& resolving_flow_every(std::uint64_t steps, FlowFeedback feedback = {});
  // Solves the device's flow to a relative tolerance in at most
  // `max_iterations` iterations.
  ModelBuilder& solving_flow_to(float tolerance, std::uint32_t max_iterations);
  // Refreshes the signal removal the strains' `degrades` rules cause, and how
  // their cells slow diffusion, every `steps` steps, spreading each cell's biomass over
  // `averaging_radius`.
  ModelBuilder& refreshing_degradation_every(std::uint64_t steps, float averaging_radius = 4.0F);
  // Cells the model holds before its storage grows.
  ModelBuilder& reserving(std::size_t cells);
  // The time step the model is meant to be advanced by.
  ModelBuilder& stepping_by(float dt);

  // What a model document says about the model besides what it computes.
  // The name a model document gives the model as a resource: lower-case
  // letters, digits, hyphens, and dots. Without one, the name is made from
  // the title.
  ModelBuilder& resource_name(std::string name);
  ModelBuilder& describing(std::string description);
  // The physical duration of one unit of model time.
  ModelBuilder& time_unit(TimeUnit unit);
  // Authors, license, citations, and dates, as the `about` member of a model
  // document.
  ModelBuilder& about(const JsonValue& about);
  // Links a strain, signal, species, or property, or with an empty name the
  // model itself, to an outside resource through a BioModels qualifier.
  ModelBuilder& reference(ReferenceSubject subject, std::string name, std::string qualifier,
                          std::string resource);

  // Throws ModelError, naming the strain and the rule, when the declaration
  // cannot run.
  [[nodiscard]] Model build() const;

 private:
  ModelDefinition definition_;
  Backend backend_{};
};

// A group of parallel links between two centerline anchors, ordered by ID.
struct CellBond {
  CellId first_id, second_id;
  std::string species;
  float first_fraction, second_fraction, rest;
  std::uint32_t count;
  float tension;
};

// A population of cells in a device, and the rules that advance it.
class Model {
 public:
  [[nodiscard]] static ModelBuilder builder(std::string name);
  // Builds a model from a definition, as `ModelBuilder::build` does.
  Model(ModelDefinition definition, Backend backend);
  // Builds the model a run holds, with the run's seed, reserved capacity,
  // and time step, on the run's backend.
  explicit Model(const RunDefinition& run);
  // The same, on another backend.
  Model(const RunDefinition& run, Backend backend);
  // Reads a model a run or `save` wrote, and continues it on the given
  // backend, whichever backend the checkpoint's run names. Throws CheckpointError for a checkpoint
  // that holds no model.
  [[nodiscard]] static Model load(const std::filesystem::path& path, Backend backend = {});
  // The same, from a checkpoint document already read.
  [[nodiscard]] static Model restore(const struct CheckpointDocument& document,
                                     Backend backend = {});

  Model(Model&&) noexcept;
  Model& operator=(Model&&) noexcept;
  ~Model();

  // Advances the rules, the population and the physics together. A
  // rejected step preserves the previous state and last accepted report.
  void step(float dt);
  // Advances up to `options.steps` steps, writing checkpoints as asked. A
  // model can be run again to continue.
  RunReport run(const RunOptions& options);
  // Writes the whole model to a checkpoint file.
  void save(const std::filesystem::path& path,
            const JsonValue& provenance = JsonValue::object({})) const;

  [[nodiscard]] const std::string& name() const noexcept;
  [[nodiscard]] double time() const noexcept;
  [[nodiscard]] std::uint64_t completed_steps() const noexcept;
  [[nodiscard]] std::size_t cell_count() const noexcept;
  // The number of cells of one strain.
  [[nodiscard]] std::size_t cell_count(const Strain& strain) const;
  [[nodiscard]] CellRange cells() const noexcept;
  [[nodiscard]] FieldView operator[](const Signal& signal) const;
  [[nodiscard]] const StepReport& last_step() const noexcept;
  [[nodiscard]] const ModelDefinition& definition() const noexcept;
  // The run this model is one of: the run it was built from, or a run of its
  // definition with no other settings, on the backend it uses.
  [[nodiscard]] RunDefinition run_definition() const;
  // The names of the model's channels, each in the order of its index.
  [[nodiscard]] const SymbolTable& symbols() const noexcept;
  [[nodiscard]] std::span<const CellBond> cell_bonds() const noexcept;
  [[nodiscard]] JsonValue matrix_state(const Signal& signal) const;
  // Which cells touch, and which walls each cell touches, from the cells'
  // geometry as it stands.
  [[nodiscard]] ContactGraph find_cell_contacts() const;
  [[nodiscard]] ExternalContactGraph find_external_contacts() const;
  // The link groups that hold cells' poles to surfaces, ordered by cell and
  // pole.
  [[nodiscard]] std::vector<Link> links() const;
  // The joints that hold the cells of chains together, ordered by `cell`.
  [[nodiscard]] std::vector<Joint> joints() const;
  // The cell a cell was divided from, or none for a founder.
  [[nodiscard]] std::optional<CellId> lineage_parent(CellId id) const noexcept;
  // Every signal's concentration at a point, in the order of the signals.
  // Throws for a point outside the lattice or inside a wall.
  [[nodiscard]] std::vector<float> sample_signals(Vec3 position) const;
  // The largest shear stress a wall exerts on the fluid of each site of the
  // device's lattice, in Pa, from its flow as last solved: x outermost, then
  // y, then z, with zero at a site that touches no wall. Throws ModelError
  // unless the device's flow is resolved, because the shallow solver carries
  // no profile across its gap.
  [[nodiscard]] std::vector<float> wall_shear_stress() const;
  // The document a checkpoint of this model holds.
  [[nodiscard]] struct CheckpointDocument checkpoint_document(
      const JsonValue& provenance = JsonValue::object({})) const;

 private:
  friend class CellRef;
  friend struct detail::ModelAccess;
  struct Impl;
  explicit Model(std::unique_ptr<Impl> impl);
  std::unique_ptr<Impl> impl_;
};

inline constexpr std::string_view document_api_version = "microsimulator.org/v1alpha1";

// The model document of a definition: kind Model, with every member that has
// a default written out. The seed and reserved capacity belong to a run and
// are not part of it.
[[nodiscard]] JsonValue model_definition_to_json(const ModelDefinition& definition);
// Reads a model document. Throws JsonError, naming the path of the member at
// fault, for anything else.
[[nodiscard]] ModelDefinition model_definition_from_json(const JsonValue& value);

// The run document of a run, in the same complete form.
[[nodiscard]] JsonValue run_definition_to_json(const RunDefinition& run);

// A model or run document with every default written out and nothing else
// changed.
[[nodiscard]] JsonValue normalize_document(const JsonValue& document);
// Omit optional fields equal to their schema defaults. Keep identity
// and application-defined data, including explicit overrides.
[[nodiscard]] JsonValue compact_document(const JsonValue& document);
// The run a document describes. A model document gives a run of that model
// with default settings.
[[nodiscard]] RunDefinition resolve_document(const JsonValue& document);

// The options that run a model as its run states: the run's stop rule,
// checkpoint cadence, and time step, and its output under `directory`, the
// folder of the run's document. An override replaces what the run states.
// Throws ModelError when neither states a step count, an output, or a time
// step.
[[nodiscard]] RunOptions run_options(const RunDefinition& run,
                                     const std::filesystem::path& directory,
                                     const RunOverrides& overrides = {});

// The definition a run builds its model from: the run's model with the run's
// seed, reserved capacity, and time step. Throws ModelError for a run that
// holds no model.
[[nodiscard]] ModelDefinition run_model_definition(const RunDefinition& run);
// The run of a definition on a backend, with the model inline and no other
// settings.
[[nodiscard]] RunDefinition run_of(const ModelDefinition& definition, Backend backend);

// A model or run document is at most this large.
inline constexpr std::size_t max_document_bytes = std::size_t{64} * 1024 * 1024;

// Reads a JSON document from a file. Throws FileError for a file that cannot
// be read or is larger than `max_document_bytes`, and JsonError for text that
// is not strict JSON.
[[nodiscard]] JsonValue read_document(const std::filesystem::path& path);
// Writes a compact document as indented text, replacing the destination in one step.
void write_document(const std::filesystem::path& path, const JsonValue& document);

// Checks a model or run document by reading it and building its model on the
// CPU backend. Returns nothing for a document that builds, all reasons why a
// model is not known to be well posed, or otherwise the first issue found.
[[nodiscard]] std::vector<DocumentIssue> validate_document(const JsonValue& document);

// The resource name made from a title: its letters and digits in lower case,
// joined by hyphens.
[[nodiscard]] std::string resource_name_from(std::string_view title);

}  // namespace microsimulator
