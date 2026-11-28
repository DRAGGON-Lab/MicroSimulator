#pragma once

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

#include "microsimulator/environment.hpp"
#include "microsimulator/json.hpp"
#include "microsimulator/simulation.hpp"
#include "microsimulator/strain.hpp"

namespace microsimulator {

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
// forces in units of `drag` times length squared per time.
struct Mechanics {
  float drag{1.0F};
  float contact_stiffness{1.0e4F};
  float wall_stiffness{1.0e6F};
  float overlap_tolerance{1.0e-3F};
  float candidate_margin{0.1F};
  float max_overlap_recovery{0.05F};
  float max_growth_fraction{0.25F};
  std::uint32_t max_iterations{20000};
  std::uint32_t max_refinements{10};
  std::uint32_t max_step_halvings{12};
  // Carries the cells with the device's flow inside the contact solve.
  bool flow_drift{false};
  // How a cell's elongation responds to the axial load its contacts put on it.
  GrowthLoadResponse load{};
  float contact_parallel_sine_threshold{0.1F};
  float contact_degeneracy_epsilon{1.0e-6F};
  float constraint_degeneracy_epsilon{1.0e-6F};
};

// How the colony feeds back on the device's flow each time it is re-solved.
struct FlowFeedback {
  // The empirical drag of packed biomass and the volume fraction it is
  // capped at.
  float drag{100.0F};
  float max_volume_fraction{0.9F};
  // The radius each cell's biomass is spread over, in length units.
  float averaging_radius{4.0F};
  // Biomass drags the fluid toward its own velocity, not toward rest.
  bool moving_biomass{false};
  // Only fixed cells resist the flow.
  bool fixed_cells_only{false};
  float tolerance{1.0e-6F};
  std::uint32_t max_iterations{50'000};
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
};

enum class StopReason : std::uint8_t { step_limit, cell_count };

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
  bool flow_resolved{false};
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

// Everything a model is declared from. A checkpoint records it, so a saved
// model resumes with no other source.
struct ModelDefinition {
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
  // Refreshes what the cells degrade every this many steps.
  std::uint64_t degradation_interval{1};
  float degradation_radius{4.0F};
  std::size_t reserved_capacity{0};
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
  // Refreshes the signal removal the strains' `degrades` rules cause every
  // `steps` steps, spreading each cell's biomass over `averaging_radius`.
  ModelBuilder& refreshing_degradation_every(std::uint64_t steps, float averaging_radius = 4.0F);
  // Cells the model holds before its storage grows.
  ModelBuilder& reserving(std::size_t cells);

  // Throws ModelError, naming the strain and the rule, when the declaration
  // cannot run.
  [[nodiscard]] Model build() const;

 private:
  ModelDefinition definition_;
  Backend backend_{};
};

// A population of cells in a device, and the rules that advance it.
class Model {
 public:
  [[nodiscard]] static ModelBuilder builder(std::string name);
  // Builds a model from a definition, as `ModelBuilder::build` does.
  Model(ModelDefinition definition, Backend backend);
  // Reads a model a run or `save` wrote, and continues it on the given
  // backend. Throws CheckpointError for a checkpoint that holds no model.
  [[nodiscard]] static Model load(const std::filesystem::path& path, Backend backend = {});

  Model(Model&&) noexcept;
  Model& operator=(Model&&) noexcept;
  ~Model();

  // Advances one step: rules, divisions, removals, then growth, contact,
  // rates, and transport over `dt`.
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
  // The names of the model's channels, each in the order of its index.
  [[nodiscard]] const SymbolTable& symbols() const noexcept;
  // The engine underneath, for solver calls and inspection the model does
  // not offer itself.
  [[nodiscard]] Simulation& simulation() noexcept;
  [[nodiscard]] const Simulation& simulation() const noexcept;
  // The document a checkpoint of this model holds.
  [[nodiscard]] struct CheckpointDocument checkpoint_document(
      const JsonValue& provenance = JsonValue::object({})) const;

 private:
  friend class CellRef;
  struct Impl;
  explicit Model(std::unique_ptr<Impl> impl);
  std::unique_ptr<Impl> impl_;
};

// The closed JSON form of a model definition.
[[nodiscard]] JsonValue model_definition_to_json(const ModelDefinition& definition);
// Throws JsonError for anything but that form.
[[nodiscard]] ModelDefinition model_definition_from_json(const JsonValue& value);

inline constexpr std::string_view model_controller_kind = "microsimulator-model";
inline constexpr std::uint32_t model_controller_version = 1;

}  // namespace microsimulator
