cmake_minimum_required(VERSION 3.25)

# pyproject.toml states the version, for the library and the Python package
# alike. The project version is its numeric part, without any pre-release
# suffix.
file(STRINGS "${CMAKE_CURRENT_LIST_DIR}/pyproject.toml" MICROSIMULATOR_VERSION_LINE
  REGEX "^version = \"[^\"]+\"$" LIMIT_COUNT 1)
if(NOT MICROSIMULATOR_VERSION_LINE MATCHES "^version = \"(([0-9]+\\.[0-9]+\\.[0-9]+)[^\"]*)\"$")
  message(FATAL_ERROR "pyproject.toml does not state a version of the form X.Y.Z")
endif()
set(MICROSIMULATOR_FULL_VERSION "${CMAKE_MATCH_1}")
set(MICROSIMULATOR_NUMERIC_VERSION "${CMAKE_MATCH_2}")

project(
  MicroSimulator
  VERSION "${MICROSIMULATOR_NUMERIC_VERSION}"
  DESCRIPTION "Microfluidic simulation of microbial populations, flow, and solute transport"
  LANGUAGES C CXX
)

option(MICROSIMULATOR_BUILD_PYTHON "Build the nanobind Python extension" ON)
option(MICROSIMULATOR_BUILD_NODE "Build the Node.js addon" OFF)
set(MICROSIMULATOR_NODE_API_INCLUDE_DIR "" CACHE PATH
  "The folder that holds node_api.h. Empty takes it from the node-api-headers package under node/.")
option(MICROSIMULATOR_BUILD_TESTS "Build C++ tests" ON)
option(MICROSIMULATOR_BUILD_EXAMPLES "Build the C++ examples" ON)
option(MICROSIMULATOR_ENABLE_CUDA "Build the native NVIDIA CUDA backend" OFF)
option(MICROSIMULATOR_CUDA_EXPERIMENTAL_SOLVE_LOOP
  "Use experimental CUDA conditional graphs for multi-block contact solves (CUDA 12.4+)" OFF)
option(MICROSIMULATOR_CUDA_STATIC_RUNTIME
  "Link the CUDA runtime statically, so the library loads on a machine without the CUDA Toolkit" OFF)

set(MICROSIMULATOR_METAL_DEFAULT OFF)
if(APPLE)
  set(MICROSIMULATOR_METAL_DEFAULT ON)
endif()
option(MICROSIMULATOR_ENABLE_METAL "Build the native Apple Metal backend" ${MICROSIMULATOR_METAL_DEFAULT})

include(GNUInstallDirs)
include(CMakePackageConfigHelpers)

add_library(microsimulator_core STATIC
  cpp/core/analysis.cpp
  cpp/core/atomic_file.cpp
  cpp/core/cell_contact_plan.cpp
  cpp/core/cell_rule_launch.cpp
  cpp/core/cell_rules.cpp
  cpp/core/channels.cpp
  cpp/core/checkpoint.cpp
  cpp/core/checkpoint_file.cpp
  cpp/core/compact_document.cpp
  cpp/core/contact_dynamics.cpp
  cpp/core/contact_graph.cpp
  cpp/core/contact_solve_plan.cpp
  cpp/core/constraints.cpp
  cpp/core/coupled_rates.cpp
  cpp/core/deposition.cpp
  cpp/core/design.cpp
  cpp/core/environment.cpp
  cpp/core/links.cpp
  cpp/core/device_projection.cpp
  cpp/core/expression.cpp
  cpp/core/external_contact_plan.cpp
  cpp/core/flow_drift_plan.cpp
  cpp/core/json.cpp
  cpp/core/masks.cpp
  cpp/core/mechanics_integration.cpp
  cpp/core/model.cpp
  cpp/core/model_json.cpp
  cpp/core/names.cpp
  cpp/core/occupancy.cpp
  cpp/core/parallel.cpp
  cpp/core/parquet_writer.cpp
  cpp/core/replay.cpp
  cpp/core/sbml.cpp
  cpp/core/scene.cpp
  cpp/core/session.cpp
  cpp/core/session_c.cpp
  cpp/core/sha256.cpp
  cpp/core/signals.cpp
  cpp/core/species.cpp
  cpp/core/strain.cpp
  cpp/core/world_state.cpp
  cpp/core/zarr_writer.cpp
  cpp/core/zstd_frame.cpp
  cpp/third_party/zstd/zstd.c
  cpp/core/simulation.cpp
  cpp/cpu/cpu_backend.cpp
  cpp/cpu/cpu_cell_rules.cpp
  cpp/cpu/cpu_contacts.cpp
  cpp/cpu/cpu_constraints.cpp
  cpp/cpu/cpu_contact_dynamics.cpp
  cpp/cpu/cpu_contact_step.cpp
  cpp/cpu/cpu_coupled.cpp
  cpp/cpu/cpu_deposition.cpp
  cpp/cpu/cpu_flow_drift.cpp
  cpp/cpu/cpu_flow.cpp
  cpp/cpu/cpu_kernel_probe.cpp
  cpp/cpu/cpu_species.cpp
)
add_library(microsimulator::core ALIAS microsimulator_core)

# The document writer uses the specification's defaults even when installed
# without the source tree. Byte arrays avoid compiler limits on string literals.
set(MICROSIMULATOR_GENERATED_DIR "${CMAKE_CURRENT_BINARY_DIR}/generated")
foreach(kind IN ITEMS model run)
  set(schema "${CMAKE_CURRENT_SOURCE_DIR}/spec/v1alpha1/${kind}.schema.json")
  set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS "${schema}")
  file(READ "${schema}" bytes HEX)
  string(REGEX REPLACE "(..)" "0x\\1," bytes "${bytes}")
  file(GENERATE OUTPUT "${MICROSIMULATOR_GENERATED_DIR}/${kind}_schema.inc" CONTENT "${bytes}")
endforeach()

target_compile_features(microsimulator_core PUBLIC cxx_std_23)
target_include_directories(microsimulator_core
  PUBLIC
    "$<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/cpp/include>"
    "$<INSTALL_INTERFACE:${CMAKE_INSTALL_INCLUDEDIR}>"
  PRIVATE cpp "${MICROSIMULATOR_GENERATED_DIR}"
)
set_target_properties(microsimulator_core PROPERTIES EXPORT_NAME core)
find_package(Threads REQUIRED)
target_link_libraries(microsimulator_core PUBLIC Threads::Threads)
# Vendored libraries, used only inside core sources.
target_include_directories(microsimulator_core SYSTEM PRIVATE cpp/third_party)
set_target_properties(microsimulator_core PROPERTIES POSITION_INDEPENDENT_CODE ON)
# Documents record the version of the library that wrote them.
target_compile_definitions(
  microsimulator_core PRIVATE MICROSIMULATOR_VERSION="${MICROSIMULATOR_FULL_VERSION}"
)

if(MICROSIMULATOR_ENABLE_METAL)
  if(NOT APPLE)
    message(FATAL_ERROR "MICROSIMULATOR_ENABLE_METAL requires an Apple platform")
  endif()

  enable_language(OBJCXX)
  find_library(MICROSIMULATOR_FOUNDATION_FRAMEWORK Foundation REQUIRED)
  find_library(MICROSIMULATOR_METAL_FRAMEWORK Metal REQUIRED)

  # Every shader source opens with the prelude, the shared definition lists it
  # gives meaning to, and the shared structure layouts.
  set(MICROSIMULATOR_METAL_SHARED_SOURCES
    cpp/metal/kernels/prelude.metal
    cpp/shared/constants.def
    cpp/include/microsimulator/rate_ops.def
    cpp/shared/device_types.h
  )

  # Embeds the shared sources followed by the given kernel sources, in order,
  # as the string microsimulator::metal::<name>_source in microsimulator/metal/<name>_source.hpp.
  function(microsimulator_embed_metal_source name)
    set(sources ${MICROSIMULATOR_METAL_SHARED_SOURCES} ${ARGN})
    list(TRANSFORM sources PREPEND "${CMAKE_CURRENT_SOURCE_DIR}/" OUTPUT_VARIABLE inputs)
    set(output "${MICROSIMULATOR_GENERATED_DIR}/microsimulator/metal/${name}_source.hpp")
    add_custom_command(
      OUTPUT "${output}"
      COMMAND "${CMAKE_COMMAND}"
        "-DINPUT=${inputs}"
        "-DOUTPUT=${output}"
        "-DSYMBOL=${name}_source"
        -P "${CMAKE_CURRENT_SOURCE_DIR}/cmake/EmbedMetalSource.cmake"
      DEPENDS ${sources} cmake/EmbedMetalSource.cmake
      VERBATIM
    )
    target_sources(microsimulator_core PRIVATE "${output}")
  endfunction()

  microsimulator_embed_metal_source(growth cpp/metal/kernels/growth.metal)
  microsimulator_embed_metal_source(species cpp/metal/kernels/species.metal)
  microsimulator_embed_metal_source(contact_dynamics
    cpp/metal/kernels/contact_solve.metal cpp/metal/kernels/contact_dynamics.metal)
  microsimulator_embed_metal_source(signals
    cpp/metal/kernels/grid_transport.metal cpp/metal/kernels/signals.metal)
  microsimulator_embed_metal_source(coupled_rates
    cpp/metal/kernels/grid_transport.metal cpp/metal/kernels/coupled_rates.metal)
  microsimulator_embed_metal_source(flow cpp/metal/kernels/flow_grid.metal cpp/metal/kernels/flow.metal)
  microsimulator_embed_metal_source(depth_flow
    cpp/metal/kernels/flow_grid.metal cpp/metal/kernels/flow_depth.metal)
  microsimulator_embed_metal_source(cell_kernels
    cpp/metal/kernels/scan.metal cpp/metal/kernels/deposition.metal
    cpp/metal/kernels/external_contacts.metal cpp/metal/kernels/cell_contacts.metal
    cpp/metal/kernels/flow_drift.metal)
  microsimulator_embed_metal_source(contact_step
    cpp/shared/contact_step_layout.h cpp/metal/kernels/scan.metal cpp/metal/kernels/external_contacts.metal
    cpp/metal/kernels/cell_contacts.metal cpp/metal/kernels/contact_solve.metal
    cpp/metal/kernels/flow_drift.metal cpp/metal/kernels/contact_step_kernels.metal
    cpp/metal/kernels/contact_step.metal)

  set(MICROSIMULATOR_METAL_OCCUPANCY_HEADER "${MICROSIMULATOR_GENERATED_DIR}/microsimulator/metal/occupancy_source.hpp")
  add_custom_command(
    OUTPUT "${MICROSIMULATOR_METAL_OCCUPANCY_HEADER}"
    COMMAND "${CMAKE_COMMAND}"
      "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/cpp/metal/kernels/occupancy.metal"
      "-DOUTPUT=${MICROSIMULATOR_METAL_OCCUPANCY_HEADER}"
      "-DSYMBOL=occupancy_source"
      -P "${CMAKE_CURRENT_SOURCE_DIR}/cmake/EmbedMetalSource.cmake"
    DEPENDS cpp/metal/kernels/occupancy.metal cmake/EmbedMetalSource.cmake
    VERBATIM
  )

  target_sources(microsimulator_core PRIVATE
    cpp/metal/metal_backend.mm
    cpp/metal/metal_cell_kernels.mm
    cpp/metal/metal_contact_step.mm
    cpp/metal/metal_flow.mm
    cpp/metal/metal_occupancy.mm
    "${MICROSIMULATOR_METAL_OCCUPANCY_HEADER}"
  )
  target_compile_definitions(microsimulator_core PRIVATE MICROSIMULATOR_HAS_METAL=1)
  target_compile_options(microsimulator_core PRIVATE "$<$<COMPILE_LANGUAGE:OBJCXX>:-fobjc-arc>")
  target_link_libraries(microsimulator_core PRIVATE
    "${MICROSIMULATOR_FOUNDATION_FRAMEWORK}"
    "${MICROSIMULATOR_METAL_FRAMEWORK}"
  )
  set_target_properties(microsimulator_core PROPERTIES OBJCXX_STANDARD 23 OBJCXX_STANDARD_REQUIRED ON)
endif()

if(MICROSIMULATOR_ENABLE_CUDA)
  if(APPLE)
    message(FATAL_ERROR "MICROSIMULATOR_ENABLE_CUDA requires a platform supported by the CUDA Toolkit")
  endif()

  enable_language(CUDA)
  find_package(CUDAToolkit REQUIRED)

  target_sources(microsimulator_core PRIVATE
    cpp/cuda/cuda_backend.cu
    cpp/cuda/cuda_cell_kernels.cu
    cpp/cuda/cuda_contact_step.cu
    cpp/cuda/cuda_flow.cu
    cpp/cuda/cuda_occupancy.cu
    cpp/cuda/kernels/occupancy.cu
    cpp/cuda/kernels/contact_dynamics.cu
    cpp/cuda/kernels/scan.cu
    cpp/cuda/kernels/coupled_rates.cu
    cpp/cuda/kernels/growth.cu
    cpp/cuda/kernels/flow.cu
    cpp/cuda/kernels/flow_depth.cu
    cpp/cuda/kernels/signals.cu
    cpp/cuda/kernels/species.cu
  )
  target_compile_definitions(microsimulator_core PRIVATE MICROSIMULATOR_HAS_CUDA=1)
  if(MICROSIMULATOR_CUDA_EXPERIMENTAL_SOLVE_LOOP)
    if(CUDAToolkit_VERSION VERSION_LESS 12.4)
      message(FATAL_ERROR "The experimental contact solve loop requires CUDA 12.4 or newer")
    endif()
    set_property(SOURCE cpp/cuda/cuda_contact_step.cu APPEND PROPERTY
      COMPILE_DEFINITIONS MICROSIMULATOR_CUDA_EXPERIMENTAL_SOLVE_LOOP=1)
  endif()
  # CUDA 13 CCCL headers require the conforming MSVC preprocessor.
  if(MSVC AND CMAKE_CUDA_COMPILER_ID STREQUAL "NVIDIA" AND
     CMAKE_CUDA_COMPILER_VERSION VERSION_GREATER_EQUAL 13.0)
    target_compile_options(microsimulator_core PRIVATE
      "$<$<COMPILE_LANGUAGE:CUDA>:-Xcompiler=/Zc:preprocessor>")
  endif()
  set_source_files_properties(cpp/cuda/kernels/occupancy.cu PROPERTIES COMPILE_OPTIONS "--fmad=false")
  # With the static runtime, the only NVIDIA library the result needs is the
  # driver's, which the runtime loads on first use. A machine without a driver
  # loads the library and reports no CUDA devices.
  if(MICROSIMULATOR_CUDA_STATIC_RUNTIME)
    set(CMAKE_CUDA_RUNTIME_LIBRARY Static)
    target_link_libraries(microsimulator_core PRIVATE CUDA::cudart_static)
  else()
    set(CMAKE_CUDA_RUNTIME_LIBRARY Shared)
    target_link_libraries(microsimulator_core PRIVATE CUDA::cudart)
  endif()
  set_target_properties(microsimulator_core PROPERTIES
    CUDA_STANDARD 20
    CUDA_STANDARD_REQUIRED ON
    CUDA_RUNTIME_LIBRARY "${CMAKE_CUDA_RUNTIME_LIBRARY}"
  )
endif()

if(MSVC)
  target_compile_options(microsimulator_core PRIVATE
    "$<$<COMPILE_LANGUAGE:CXX>:/W4;/permissive->"
  )
else()
  target_compile_options(microsimulator_core PRIVATE
    "$<$<COMPILE_LANGUAGE:CXX>:-Wall;-Wextra;-Wpedantic;-Wconversion>"
    "$<$<COMPILE_LANGUAGE:OBJCXX>:-Wall;-Wextra;-Wpedantic;-Wconversion>"
  )
endif()

if(MICROSIMULATOR_BUILD_PYTHON)
  # A Python package build names the stable ABI component, and the extension
  # then loads in every Python from 3.12 on. Other builds target the
  # interpreter they find.
  find_package(Python 3.12
    COMPONENTS Interpreter Development.Module ${SKBUILD_SABI_COMPONENT} REQUIRED)
  find_package(nanobind CONFIG REQUIRED)

  nanobind_add_module(
    _core
    STABLE_ABI
    cpp/python/analysis_bindings.cpp
    cpp/python/bindings.cpp
    cpp/python/design_bindings.cpp
    cpp/python/masks_bindings.cpp
    cpp/python/model_bindings.cpp
    cpp/python/occupancy_bindings.cpp
    cpp/python/replay_bindings.cpp
    cpp/python/sbml_bindings.cpp
    cpp/python/serialization_bindings.cpp
    cpp/python/session_bindings.cpp
  )
  target_link_libraries(_core PRIVATE microsimulator::core)
  install(TARGETS _core LIBRARY DESTINATION microsimulator)
endif()

if(MICROSIMULATOR_BUILD_NODE)
  # Node-API is a stable binary interface, so one addon serves every Node.js
  # release that implements the version named here. Its headers come from the
  # node-api-headers package, and its symbols from the program that loads the
  # addon.
  set(MICROSIMULATOR_NODE_PACKAGE_DIR "${CMAKE_CURRENT_SOURCE_DIR}/node")
  function(microsimulator_node_api_headers expression output)
    execute_process(
      COMMAND node -p "require('node-api-headers').${expression}"
      WORKING_DIRECTORY "${MICROSIMULATOR_NODE_PACKAGE_DIR}"
      OUTPUT_VARIABLE value
      OUTPUT_STRIP_TRAILING_WHITESPACE
      RESULT_VARIABLE failed
    )
    if(failed)
      message(FATAL_ERROR
        "node-api-headers is not installed under node/. Run pnpm install, or set "
        "MICROSIMULATOR_NODE_API_INCLUDE_DIR to the folder that holds node_api.h.")
    endif()
    set(${output} "${value}" PARENT_SCOPE)
  endfunction()
  if(NOT MICROSIMULATOR_NODE_API_INCLUDE_DIR)
    microsimulator_node_api_headers(include_dir MICROSIMULATOR_NODE_API_INCLUDE_DIR)
  endif()

  add_library(microsimulator_node MODULE cpp/node/addon.cpp)
  target_include_directories(microsimulator_node SYSTEM PRIVATE "${MICROSIMULATOR_NODE_API_INCLUDE_DIR}")
  target_compile_definitions(microsimulator_node PRIVATE NAPI_VERSION=8)
  target_link_libraries(microsimulator_node PRIVATE microsimulator::core)
  # The generator expressions keep a generator with several configurations
  # from adding a folder of its own, so the addon is always at one path.
  set_target_properties(microsimulator_node PROPERTIES
    PREFIX ""
    SUFFIX ".node"
    OUTPUT_NAME microsimulator
    LIBRARY_OUTPUT_DIRECTORY "$<1:${CMAKE_CURRENT_BINARY_DIR}>"
    RUNTIME_OUTPUT_DIRECTORY "$<1:${CMAKE_CURRENT_BINARY_DIR}>"
  )
  if(APPLE)
    target_link_options(microsimulator_node PRIVATE "LINKER:-undefined,dynamic_lookup")
  elseif(MSVC)
    # Windows resolves the symbols at link time, from an import library made
    # of the definitions the headers package holds.
    microsimulator_node_api_headers(def_paths.node_api_def MICROSIMULATOR_NODE_API_DEF)
    set(MICROSIMULATOR_NODE_API_LIB "${CMAKE_CURRENT_BINARY_DIR}/node_api.lib")
    execute_process(
      COMMAND "${CMAKE_AR}" "/def:${MICROSIMULATOR_NODE_API_DEF}"
        "/out:${MICROSIMULATOR_NODE_API_LIB}" ${CMAKE_STATIC_LINKER_FLAGS}
      COMMAND_ERROR_IS_FATAL ANY
    )
    target_link_libraries(microsimulator_node PRIVATE "${MICROSIMULATOR_NODE_API_LIB}")
  endif()
endif()

# A Python package build installs the extension alone. Any other build
# installs the library, its headers, and a package that find_package reads.
if(NOT DEFINED SKBUILD_PROJECT_VERSION)
  install(TARGETS microsimulator_core EXPORT microsimulatorTargets
    ARCHIVE DESTINATION "${CMAKE_INSTALL_LIBDIR}"
  )
  install(DIRECTORY cpp/include/ DESTINATION "${CMAKE_INSTALL_INCLUDEDIR}")
  install(EXPORT microsimulatorTargets
    NAMESPACE microsimulator::
    DESTINATION "${CMAKE_INSTALL_LIBDIR}/cmake/microsimulator"
  )
  configure_package_config_file(
    cmake/microsimulatorConfig.cmake.in
    "${CMAKE_CURRENT_BINARY_DIR}/microsimulatorConfig.cmake"
    INSTALL_DESTINATION "${CMAKE_INSTALL_LIBDIR}/cmake/microsimulator"
  )
  write_basic_package_version_file(
    "${CMAKE_CURRENT_BINARY_DIR}/microsimulatorConfigVersion.cmake"
    VERSION "${PROJECT_VERSION}"
    COMPATIBILITY SameMinorVersion
  )
  install(FILES
    "${CMAKE_CURRENT_BINARY_DIR}/microsimulatorConfig.cmake"
    "${CMAKE_CURRENT_BINARY_DIR}/microsimulatorConfigVersion.cmake"
    DESTINATION "${CMAKE_INSTALL_LIBDIR}/cmake/microsimulator"
  )
endif()

if(MICROSIMULATOR_BUILD_EXAMPLES)
  foreach(example colony trap quorum_clock)
    add_executable(microsimulator_example_${example} examples/cpp/${example}.cpp)
    target_link_libraries(microsimulator_example_${example} PRIVATE microsimulator::core)
    set_target_properties(microsimulator_example_${example} PROPERTIES OUTPUT_NAME ${example})
  endforeach()
endif()

if(MICROSIMULATOR_BUILD_TESTS)
  include(CTest)
  add_test(NAME layering
    COMMAND "${CMAKE_COMMAND}" "-DSOURCE_DIR=${CMAKE_CURRENT_SOURCE_DIR}"
      -P "${CMAKE_CURRENT_SOURCE_DIR}/cmake/CheckLayering.cmake")
  add_executable(microsimulator_occupancy_conformance_test tests/conformance/occupancy_conformance_test.cpp)
  target_link_libraries(microsimulator_occupancy_conformance_test PRIVATE microsimulator::core)
  add_test(NAME occupancy_conformance COMMAND microsimulator_occupancy_conformance_test)
  set_tests_properties(occupancy_conformance PROPERTIES LABELS conformance SKIP_RETURN_CODE 77)
  add_executable(microsimulator_world_state_test tests/cpp/world_state_test.cpp)
  target_link_libraries(microsimulator_world_state_test PRIVATE microsimulator::core)
  add_test(NAME world_state COMMAND microsimulator_world_state_test)

  add_executable(microsimulator_contact_geometry_test tests/cpp/contact_geometry_test.cpp)
  target_link_libraries(microsimulator_contact_geometry_test PRIVATE microsimulator::core)
  add_test(NAME contact_geometry COMMAND microsimulator_contact_geometry_test)

  add_executable(microsimulator_constraint_geometry_test tests/cpp/constraint_geometry_test.cpp)
  target_link_libraries(microsimulator_constraint_geometry_test PRIVATE microsimulator::core)
  add_test(NAME constraint_geometry COMMAND microsimulator_constraint_geometry_test)

  add_executable(microsimulator_contact_dynamics_test tests/cpp/contact_dynamics_test.cpp)
  target_link_libraries(microsimulator_contact_dynamics_test PRIVATE microsimulator::core)
  add_test(NAME contact_dynamics COMMAND microsimulator_contact_dynamics_test)

  # Exercise the CUDA staging allocator with ordinary host memory on every platform.
  add_executable(microsimulator_cuda_contact_transfers_test tests/cpp/cuda_contact_transfers_test.cpp)
  target_link_libraries(microsimulator_cuda_contact_transfers_test PRIVATE microsimulator::core)
  target_include_directories(microsimulator_cuda_contact_transfers_test PRIVATE cpp)
  add_test(NAME cuda_contact_transfers COMMAND microsimulator_cuda_contact_transfers_test)

  add_executable(microsimulator_parallel_test tests/cpp/parallel_test.cpp)
  target_link_libraries(microsimulator_parallel_test PRIVATE microsimulator::core)
  target_include_directories(microsimulator_parallel_test PRIVATE cpp)
  add_test(NAME parallel COMMAND microsimulator_parallel_test)

  add_executable(microsimulator_thread_invariance_test tests/cpp/thread_invariance_test.cpp)
  target_link_libraries(microsimulator_thread_invariance_test PRIVATE microsimulator::core)
  add_test(NAME thread_invariance COMMAND microsimulator_thread_invariance_test)

  add_executable(microsimulator_species_test tests/cpp/species_test.cpp)
  target_link_libraries(microsimulator_species_test PRIVATE microsimulator::core)
  add_test(NAME species COMMAND microsimulator_species_test)

  add_executable(microsimulator_expression_test tests/cpp/expression_test.cpp)
  target_link_libraries(microsimulator_expression_test PRIVATE microsimulator::core)
  add_test(NAME expression COMMAND microsimulator_expression_test)

  add_executable(microsimulator_device_projection_test tests/cpp/device_projection_test.cpp)
  target_link_libraries(microsimulator_device_projection_test PRIVATE microsimulator::core)
  add_test(NAME device_projection COMMAND microsimulator_device_projection_test)

  # The documented examples run for a few steps, so that they keep compiling
  # and running as the library changes.
  if(MICROSIMULATOR_BUILD_EXAMPLES)
    add_test(NAME example_colony COMMAND microsimulator_example_colony 60)
    add_test(NAME example_trap COMMAND microsimulator_example_trap 60)
    add_test(NAME example_quorum_clock COMMAND microsimulator_example_quorum_clock 40)
  endif()

  add_executable(microsimulator_model_test tests/cpp/model_test.cpp)
  target_link_libraries(microsimulator_model_test PRIVATE microsimulator::core)
  add_test(NAME model COMMAND microsimulator_model_test)

  # The C++ programs that the model API for TypeScript writes, compiled and
  # run against the models they were written from.
  add_executable(microsimulator_generated_sources_test tests/cpp/generated_sources_test.cpp)
  target_link_libraries(microsimulator_generated_sources_test PRIVATE microsimulator::core)
  add_test(NAME generated_sources
    COMMAND microsimulator_generated_sources_test "${CMAKE_CURRENT_SOURCE_DIR}")

  add_executable(microsimulator_analysis_test tests/cpp/analysis_test.cpp)
  target_link_libraries(microsimulator_analysis_test PRIVATE microsimulator::core)
  add_test(NAME analysis COMMAND microsimulator_analysis_test)

  add_executable(microsimulator_design_test tests/cpp/design_test.cpp)
  target_link_libraries(microsimulator_design_test PRIVATE microsimulator::core)
  add_test(NAME design
    COMMAND microsimulator_design_test
      "${CMAKE_CURRENT_SOURCE_DIR}/python/tests/fixtures/design/trap_chamber.scene.json")

  add_executable(microsimulator_masks_test tests/cpp/masks_test.cpp)
  target_link_libraries(microsimulator_masks_test PRIVATE microsimulator::core)
  add_test(NAME masks
    COMMAND microsimulator_masks_test
      "${CMAKE_CURRENT_SOURCE_DIR}/docs/assets/devices/prindle.dxf")

  add_executable(microsimulator_replay_test tests/cpp/replay_test.cpp)
  target_link_libraries(microsimulator_replay_test PRIVATE microsimulator::core)
  add_test(NAME replay COMMAND microsimulator_replay_test)

  add_executable(microsimulator_sbml_test tests/cpp/sbml_test.cpp)
  target_link_libraries(microsimulator_sbml_test PRIVATE microsimulator::core)
  add_test(NAME sbml
    COMMAND microsimulator_sbml_test
      "${CMAKE_CURRENT_SOURCE_DIR}/examples/sbml_repressilator.xml")

  add_executable(microsimulator_session_class_test tests/cpp/session_test.cpp)
  target_link_libraries(microsimulator_session_class_test PRIVATE microsimulator::core)
  add_test(NAME session_class COMMAND microsimulator_session_class_test)

  # The session interface is C, so its test is compiled as C: the header is
  # then held to the language its callers use.
  add_executable(microsimulator_session_test tests/c/session_test.c)
  set_target_properties(microsimulator_session_test PROPERTIES C_STANDARD 11 C_STANDARD_REQUIRED ON)
  target_link_libraries(microsimulator_session_test PRIVATE microsimulator::core)
  add_test(NAME session
    COMMAND microsimulator_session_test
      "${CMAKE_CURRENT_SOURCE_DIR}/spec/v1alpha1"
      "${CMAKE_CURRENT_BINARY_DIR}")

  # A session's frames against the models they show, and against the fixture
  # of one that the desktop app's tests read.
  add_executable(microsimulator_session_frame_test tests/cpp/session_frame_test.cpp)
  target_link_libraries(microsimulator_session_frame_test PRIVATE microsimulator::core)
  add_test(NAME session_frame
    COMMAND microsimulator_session_frame_test
      "${CMAKE_CURRENT_SOURCE_DIR}/spec/v1alpha1"
      "${CMAKE_CURRENT_SOURCE_DIR}/desktop/tests/fixtures/session-frame.txt")

  add_executable(microsimulator_model_spec_test tests/cpp/model_spec_test.cpp)
  target_link_libraries(microsimulator_model_spec_test PRIVATE microsimulator::core)
  # The C++ examples each save the model they declare, without stepping it,
  # and the specification test compares what they saved with the fixture of
  # the same model.
  if(MICROSIMULATOR_BUILD_EXAMPLES)
    set(MICROSIMULATOR_SPEC_CHECKPOINTS "${CMAKE_CURRENT_BINARY_DIR}/spec-cpp")
    file(MAKE_DIRECTORY "${MICROSIMULATOR_SPEC_CHECKPOINTS}")
    foreach(example colony trap quorum_clock)
      string(REPLACE "_" "-" fixture "${example}")
      add_test(
        NAME example_${example}_model
        COMMAND microsimulator_example_${example} 0
                "${MICROSIMULATOR_SPEC_CHECKPOINTS}/cpp-${fixture}.json"
      )
      set_tests_properties(example_${example}_model PROPERTIES FIXTURES_SETUP example_models)
    endforeach()
    add_test(
      NAME model_spec
      COMMAND microsimulator_model_spec_test ${CMAKE_CURRENT_SOURCE_DIR}/spec/v1alpha1
              "${MICROSIMULATOR_SPEC_CHECKPOINTS}"
    )
    set_tests_properties(model_spec PROPERTIES FIXTURES_REQUIRED example_models)
  else()
    add_test(
      NAME model_spec
      COMMAND microsimulator_model_spec_test ${CMAKE_CURRENT_SOURCE_DIR}/spec/v1alpha1
    )
  endif()
  set_tests_properties(model_spec PROPERTIES LABELS conformance)

  add_executable(microsimulator_signal_grid_test tests/cpp/signal_grid_test.cpp)
  target_link_libraries(microsimulator_signal_grid_test PRIVATE microsimulator::core)
  add_test(NAME signal_grid COMMAND microsimulator_signal_grid_test)

  add_executable(microsimulator_coupled_rates_test tests/cpp/coupled_rates_test.cpp)
  target_link_libraries(microsimulator_coupled_rates_test PRIVATE microsimulator::core)
  add_test(NAME coupled_rates COMMAND microsimulator_coupled_rates_test)

  add_executable(microsimulator_flow_test tests/cpp/flow_test.cpp)
  target_link_libraries(microsimulator_flow_test PRIVATE microsimulator::core)
  target_include_directories(microsimulator_flow_test PRIVATE cpp)
  add_test(NAME flow COMMAND microsimulator_flow_test)

  add_executable(microsimulator_json_test tests/cpp/json_test.cpp)
  target_link_libraries(microsimulator_json_test PRIVATE microsimulator::core)
  add_test(NAME json COMMAND microsimulator_json_test)

  add_executable(microsimulator_json_reader_test tests/cpp/json_reader_test.cpp)
  target_link_libraries(microsimulator_json_reader_test PRIVATE microsimulator::core)
  target_include_directories(microsimulator_json_reader_test PRIVATE cpp)
  add_test(NAME json_reader COMMAND microsimulator_json_reader_test)

  add_executable(microsimulator_sha256_test tests/cpp/sha256_test.cpp)
  target_link_libraries(microsimulator_sha256_test PRIVATE microsimulator::core)
  add_test(NAME sha256 COMMAND microsimulator_sha256_test)

  add_executable(microsimulator_atomic_file_test tests/cpp/atomic_file_test.cpp)
  target_link_libraries(microsimulator_atomic_file_test PRIVATE microsimulator::core)
  add_test(NAME atomic_file COMMAND microsimulator_atomic_file_test)

  add_executable(microsimulator_checkpoint_file_test tests/cpp/checkpoint_file_test.cpp)
  target_link_libraries(microsimulator_checkpoint_file_test PRIVATE microsimulator::core)
  add_test(NAME checkpoint_file COMMAND microsimulator_checkpoint_file_test)

  add_executable(microsimulator_scene_test tests/cpp/scene_test.cpp)
  target_link_libraries(microsimulator_scene_test PRIVATE microsimulator::core)
  add_test(
    NAME scene
    COMMAND microsimulator_scene_test
            ${CMAKE_CURRENT_SOURCE_DIR}/desktop/tests/fixtures/channels-v3.scene.json
  )

  add_executable(microsimulator_checkpoint_test tests/cpp/checkpoint_test.cpp)
  target_link_libraries(microsimulator_checkpoint_test PRIVATE microsimulator::core)
  target_include_directories(microsimulator_checkpoint_test PRIVATE tests/conformance)
  add_test(NAME checkpoint COMMAND microsimulator_checkpoint_test)
  set_tests_properties(checkpoint PROPERTIES LABELS conformance)

  add_executable(microsimulator_growth_conformance_test tests/conformance/growth_conformance_test.cpp)
  target_link_libraries(microsimulator_growth_conformance_test PRIVATE microsimulator::core)
  add_test(NAME growth_conformance COMMAND microsimulator_growth_conformance_test)
  set_tests_properties(growth_conformance PROPERTIES LABELS conformance)

  add_executable(microsimulator_backend_contract_conformance_test
    tests/conformance/backend_contract_conformance_test.cpp
  )
  target_link_libraries(microsimulator_backend_contract_conformance_test PRIVATE microsimulator::core)
  add_test(NAME backend_contract_conformance COMMAND microsimulator_backend_contract_conformance_test)
  set_tests_properties(backend_contract_conformance PROPERTIES LABELS conformance)

  add_executable(microsimulator_species_conformance_test
    tests/conformance/species_conformance_test.cpp
  )
  target_link_libraries(microsimulator_species_conformance_test PRIVATE microsimulator::core)
  add_test(NAME species_conformance COMMAND microsimulator_species_conformance_test)
  set_tests_properties(species_conformance PROPERTIES LABELS conformance)

  add_executable(microsimulator_signal_grid_conformance_test
    tests/conformance/signal_grid_conformance_test.cpp
  )
  target_link_libraries(microsimulator_signal_grid_conformance_test PRIVATE microsimulator::core)
  add_test(NAME signal_grid_conformance COMMAND microsimulator_signal_grid_conformance_test)
  set_tests_properties(signal_grid_conformance PROPERTIES LABELS conformance)

  add_executable(microsimulator_coupled_rates_conformance_test
    tests/conformance/coupled_rates_conformance_test.cpp
  )
  target_link_libraries(microsimulator_coupled_rates_conformance_test PRIVATE microsimulator::core)
  add_test(NAME coupled_rates_conformance COMMAND microsimulator_coupled_rates_conformance_test)
  set_tests_properties(coupled_rates_conformance PROPERTIES LABELS conformance)

  add_executable(microsimulator_cell_rules_conformance_test
    tests/conformance/cell_rules_conformance_test.cpp
  )
  target_link_libraries(microsimulator_cell_rules_conformance_test PRIVATE microsimulator::core)
  add_test(NAME cell_rules_conformance COMMAND microsimulator_cell_rules_conformance_test)
  set_tests_properties(cell_rules_conformance PROPERTIES LABELS conformance)

  add_executable(microsimulator_cell_kernels_conformance_test
    tests/conformance/cell_kernels_conformance_test.cpp
  )
  target_link_libraries(microsimulator_cell_kernels_conformance_test PRIVATE microsimulator::core)
  add_test(NAME cell_kernels_conformance COMMAND microsimulator_cell_kernels_conformance_test)
  set_tests_properties(cell_kernels_conformance PROPERTIES LABELS conformance)

  add_executable(microsimulator_flow_conformance_test
    tests/conformance/flow_conformance_test.cpp
  )
  target_link_libraries(microsimulator_flow_conformance_test PRIVATE microsimulator::core)
  target_include_directories(microsimulator_flow_conformance_test PRIVATE tests/conformance)
  add_test(NAME flow_conformance COMMAND microsimulator_flow_conformance_test)
  set_tests_properties(flow_conformance PROPERTIES LABELS conformance)
  add_test(NAME flow_resolved_conformance COMMAND microsimulator_flow_conformance_test resolved)
  set_tests_properties(flow_resolved_conformance PROPERTIES LABELS conformance)

  # Tests each backend's kernels against the exact worked examples of lean/.
  add_executable(microsimulator_worked_examples_test
    tests/conformance/worked_examples_test.cpp
  )
  target_link_libraries(microsimulator_worked_examples_test PRIVATE microsimulator::core)
  target_include_directories(microsimulator_worked_examples_test PRIVATE cpp tests/conformance)
  if(MICROSIMULATOR_ENABLE_METAL)
    target_compile_definitions(microsimulator_worked_examples_test PRIVATE MICROSIMULATOR_HAS_METAL=1)
  endif()
  if(MICROSIMULATOR_ENABLE_CUDA)
    target_compile_definitions(microsimulator_worked_examples_test PRIVATE MICROSIMULATOR_HAS_CUDA=1)
  endif()
  add_test(NAME worked_examples
    COMMAND microsimulator_worked_examples_test "${CMAKE_CURRENT_SOURCE_DIR}/tests/examples")
  set_tests_properties(worked_examples PROPERTIES LABELS conformance)

  add_executable(microsimulator_lifecycle_conformance_test
    tests/conformance/lifecycle_conformance_test.cpp
  )
  target_link_libraries(microsimulator_lifecycle_conformance_test PRIVATE microsimulator::core)
  add_test(NAME lifecycle_conformance COMMAND microsimulator_lifecycle_conformance_test)
  set_tests_properties(lifecycle_conformance PROPERTIES LABELS conformance)

  add_executable(microsimulator_trajectory_conformance_test
    tests/conformance/trajectory_conformance_test.cpp
  )
  target_link_libraries(microsimulator_trajectory_conformance_test PRIVATE microsimulator::core)
  add_test(NAME trajectory_conformance COMMAND microsimulator_trajectory_conformance_test)
  set_tests_properties(trajectory_conformance PROPERTIES LABELS conformance)

  add_executable(microsimulator_contact_conformance_test
    tests/conformance/contact_conformance_test.cpp
  )
  target_link_libraries(microsimulator_contact_conformance_test PRIVATE microsimulator::core)
  add_test(NAME contact_conformance COMMAND microsimulator_contact_conformance_test)
  set_tests_properties(contact_conformance PROPERTIES LABELS conformance)

  add_executable(microsimulator_constraint_conformance_test
    tests/conformance/constraint_conformance_test.cpp
  )
  target_link_libraries(microsimulator_constraint_conformance_test PRIVATE microsimulator::core)
  add_test(NAME constraint_conformance COMMAND microsimulator_constraint_conformance_test)
  set_tests_properties(constraint_conformance PROPERTIES LABELS conformance)

  add_executable(microsimulator_contact_dynamics_conformance_test
    tests/conformance/contact_dynamics_conformance_test.cpp
  )
  target_link_libraries(microsimulator_contact_dynamics_conformance_test PRIVATE microsimulator::core)
  add_test(NAME contact_dynamics_conformance COMMAND microsimulator_contact_dynamics_conformance_test)
  set_tests_properties(contact_dynamics_conformance PROPERTIES LABELS conformance)

  if(MICROSIMULATOR_ENABLE_CUDA)
    add_executable(microsimulator_cuda_runtime_gate_test
      tests/conformance/cuda_runtime_gate_test.cpp
    )
    target_link_libraries(microsimulator_cuda_runtime_gate_test PRIVATE microsimulator::core)
    add_test(NAME cuda_runtime_gate COMMAND microsimulator_cuda_runtime_gate_test)
    set_property(TEST cuda_runtime_gate PROPERTY LABELS conformance cuda)
  endif()

  if(MICROSIMULATOR_ENABLE_METAL)
    add_executable(microsimulator_metal_runtime_gate_test
      tests/conformance/metal_runtime_gate_test.cpp
    )
    target_link_libraries(microsimulator_metal_runtime_gate_test PRIVATE microsimulator::core)
    add_test(NAME metal_runtime_gate COMMAND microsimulator_metal_runtime_gate_test)
    set_property(TEST metal_runtime_gate PROPERTY LABELS conformance metal)
  endif()

  # Assertions are the test checks; keep them active in every build type.
  get_property(microsimulator_test_targets DIRECTORY PROPERTY BUILDSYSTEM_TARGETS)
  foreach(microsimulator_test_target IN LISTS microsimulator_test_targets)
    if(microsimulator_test_target MATCHES "^microsimulator_.*_test$")
      if(MSVC)
        target_compile_options(${microsimulator_test_target} PRIVATE /UNDEBUG)
      else()
        target_compile_options(${microsimulator_test_target} PRIVATE -UNDEBUG)
      endif()
    endif()
  endforeach()
endif()
