#!/usr/bin/env bash
# Check native contact geometry and CPU bond tension against an
# isolated NUFEB-2 pair law in separate processes against the same fixture.
set -euo pipefail

if [[ $# -ne 2 ]]; then
  echo "Usage: $0 CPU_DEBUG_BUILD NUFEB_2_CHECKOUT" >&2
  exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
build=$1
peer=$2
rev=e408dd01810aad117f232f16a98be0ab1ec58a5a
src=src/NUFEB/fix_adhesion_bacillus
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cxx=${CXX:-c++}

# Read the pinned methods from a trusted local checkout. Keep the peer code
# and its executable outside the project and independent of MicroSimulator.
git -C "$peer" show "$rev:$src.cpp" > "$work/fix.cpp"
git -C "$peer" show "$rev:$src.h" > "$work/fix.h"
cat > "$work/peer.cpp" <<'CPP'
#include <cmath>
#include <initializer_list>
#include <cstdio>
struct AtomVecBacillus {
  struct Bonus { double diameter; };
  double z;
  void get_pole_coords(int i, double* a, double* b) {
    a[0] = i ? 0.5 : -1;
    b[0] = i ? 0.5 : 1;
    a[1] = i ? -0.75 : 0;
    b[1] = i ? 1.25 : 0;
    a[2] = b[2] = i ? z : 2;
  }
};
struct Force { int newton_pair = 1; };
struct FixAdhesionBacillus {
  Force* force;
CPP
sed -n '/void rod_against_rod/,/^};/p' "$work/fix.h" >> "$work/peer.cpp"
grep '^#define EPSILON' "$work/fix.cpp" >> "$work/peer.cpp"
sed -n '/^void FixAdhesionBacillus::rod_against_rod/,$p' "$work/fix.cpp" >> "$work/peer.cpp"
cat >> "$work/peer.cpp" <<'CPP'
int main() {
  Force force;
  AtomVecBacillus rods;
  AtomVecBacillus::Bonus shape{1};
  auto* p = &shape;
  FixAdhesionBacillus fix{&force, 4, 1.0/128, &rods};
  double gap;
  while (std::scanf("%lf", &gap) == 1) {
    rods.z = 3 + gap;
    double a[]{0,0,2}, b[]{0.5,0.25,rods.z}, *x[]{a,b}, mass[]{1,1};
    double fa[3]{}, fb[3]{}, *f[]{fa,fb}, ta[3]{}, tb[3]{}, *t[]{ta,tb};
    fix.rod_against_rod(0,1,x,nullptr,f,t,nullptr,mass,p,p);
    for (auto* v : {fa,fb,ta,tb}) std::printf("%.17g %.17g %.17g ", v[0],v[1],v[2]);
    std::puts("");
  }
}
CPP
cat > "$work/geometry.cpp" <<'CPP'
#include "microsimulator/microsimulator.hpp"
#include <cstdio>
namespace ms = microsimulator;
int main() {
  float gap;
  while (std::scanf("%f", &gap) == 1) {
    // Bind four links at contact, then impose the requested gap. Use
    // fixed cells so that neither drag nor inertial motion affects force.
    auto protein = ms::Species{"A"}.with_cell_adhesion(
        {.half_density=.25f, .binding_rate=1e5f, .strength=.025f,
         .stiffness=2, .reach=1.f/128, .sites=4});
    auto strain = ms::Strain{"rod"}.with_radius(.5f).expresses(protein,0.f).starting_with(protein,1.f);
    auto pair = [&](float g) {
      return ms::Model::builder("held").on(ms::Backend::experimental_cpu()).inoculate(strain,
          {{.position={0,0,2}, .direction={1,0,0}, .length=2, .fixed=true},
           {.position={0.5f,0.25f,3+g}, .direction={0,1,0}, .length=2, .fixed=true}}).build();
    };
    auto held = pair(0);
    held.step(.01f);
    if (held.cell_bonds().size()!=1 || held.cell_bonds()[0].count!=4) return 2;
    auto document = held.checkpoint_document();
    document.simulation.world.cells[1].position.z+=gap;
    auto pulled = ms::Model::restore(document, ms::Backend::experimental_cpu());
    pulled.step(.01f);
    if (pulled.cell_bonds().size()!=1) return 3;
    auto bond=pulled.cell_bonds()[0];
    if (gap>=1.f/128) {
      auto free=pair(gap);
      free.step(.01f);
      if (!free.cell_bonds().empty()) return 4;
    }
    auto model = ms::Model::builder("crossed")
        .inoculate(ms::Strain{"rod"}.with_radius(0.5f),
          {{.position={0,0,2}, .direction={1,0,0}, .length=2},
           {.position={0.5f,0.25f,3+gap}, .direction={0,1,0}, .length=2}})
        .build();
    auto graph = model.find_cell_contacts();
    if (graph.size() != 1) return 1;
    auto c = graph.contacts()[0];
    auto n = c.normal;
    auto p = c.point_on_first;
    std::printf("%.9g %.9g %.9g %.9g %.9g %.9g %.9g %.9g %.9g %.9g\n",
                c.signed_separation,n.x,n.y,n.z,p.x,p.y,p.z,
                bond.first_fraction,bond.second_fraction,bond.tension);
  }
}
CPP
"$cxx" -std=c++17 "$work/peer.cpp" -o "$work/peer"
"$cxx" -std=c++23 -I"$root/cpp/include" -I"$build/generated" "$work/geometry.cpp" \
  "$build/libmicrosimulator_core.a" -pthread -o "$work/geometry"
python3 - "$work" <<'PY'
import math
import pathlib
import subprocess
import sys

work = pathlib.Path(sys.argv[1])
gaps = [i / 512 for i in (-2, 0, 1, 2, 3, 4, 5)]

def run(name):
    data = "".join(f"{g}\n" for g in gaps)
    rows = subprocess.check_output([work / name], input=data, text=True).splitlines()
    if len(rows) != len(gaps):
        raise SystemExit(f"{name} returned {len(rows)} rows")
    return [list(map(float, row.split())) for row in rows]

def check(name, gap, values, expected, tol):
    if len(values) != len(expected) or any(
        not math.isclose(x, y, abs_tol=tol, rel_tol=0) for x, y in zip(values, expected)
    ):
        raise SystemExit(f"{name} at gap {gap}: got {values}, expected {expected}")

geometry = run("geometry")
peer = run("peer")
print("gap        MS_gap     MS_tension NUFEB_Faz  NUFEB_Tay  NUFEB_Tbx")
for g, row, vector in zip(gaps, geometry, peer):
    check("MicroSimulator geometry", g, row[:9], [g,0,0,1,0.5,0,2.5,0.25,-0.125], 1e-6)
    f = 8 * g if 0 < g < 1/128 else 0
    check("NUFEB pair law", g, vector,
          [0,0,f, 0,0,-f, 0,-0.5*f,0, 0.25*f,0,0], 1e-12)
    check("bound tension", g, [row[9]], [max(0,8*g)], 1e-5)
    if 0 < g < 1/128:
        check("pair tension vs NUFEB", g, [row[9]], [vector[2]], 1e-5)
    print(" ".join(f"{v:10.7f}" for v in (g,row[0],row[9],vector[2],vector[7],vector[9])))
print("PASS. Geometry, anchors, tension on the shared branch, and distinct cutoff behavior verified.")
PY
