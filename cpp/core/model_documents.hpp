#pragma once

#include <string_view>

#include "core/json_reader.hpp"
#include "microsimulator/model.hpp"

// Checks of a model document's descriptive members that the document codec
// and the model builder share.
namespace microsimulator::detail {

// The path of a strain's member within a model document's spec.
[[nodiscard]] inline std::string strain_path(std::size_t index, std::string_view member = {}) {
  auto path = ".strains[" + std::to_string(index) + "]";
  if (!member.empty()) {
    path += '.';
    path += member;
  }
  return path;
}

// Reads the `about` member of a model document and returns it with empty
// members left out. Throws JsonError for an unknown member, an ORCID that is
// not an ORCID URL, a citation that is not a URI, or a date that is not an
// RFC 3339 date and time.
[[nodiscard]] JsonValue decode_about(const JsonValue& value, const JsonPath& path);

// Throws JsonError unless the reference names its subject as its kind needs,
// its qualifier is a BioModels qualifier, and its resource is an absolute URI.
void check_reference(const ModelReference& reference, const JsonPath& path);

// Whether a name can be a resource's: a DNS subdomain.
[[nodiscard]] bool is_resource_name(std::string_view name) noexcept;

// The UCUM code of a time unit: "s", "min", or "h".
[[nodiscard]] std::string_view time_unit_code(TimeUnit unit) noexcept;

// The name a document gives a reference subject, such as "Species".
[[nodiscard]] std::string_view reference_subject_name(ReferenceSubject subject) noexcept;

}  // namespace microsimulator::detail
