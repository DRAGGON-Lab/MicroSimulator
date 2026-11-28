// A colony growing in a round dish: the smallest model that does something.
//
// Usage: colony [steps] [output.json]

#include <cstdio>
#include <cstdlib>
#include <string>

#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

int main(int argc, char** argv) {
  const auto steps = argc > 1 ? std::strtoull(argv[1], nullptr, 10) : 400;
  const std::string output = argc > 2 ? argv[2] : "";

  auto colony = ms::Strain{"colony"}.grows(1.0F).divides_at(ms::uniform(3.2F, 3.8F), ms::Jitter::xy);

  auto model = ms::Model::builder("colony")
                   .seed(1)
                   .inside(ms::Dish{.radius = 30.0F, .height = 2.0F})
                   .inoculate(colony, {{.position = {0, 0, 0}}})
                   .build();

  const auto report = model.run({.steps = steps, .dt = 0.02F, .output = output, .overwrite = true});
  std::printf("%llu steps, time %.2f, %zu cells\n",
              static_cast<unsigned long long>(report.completed_steps), report.time,
              report.cell_count);
  return 0;
}
