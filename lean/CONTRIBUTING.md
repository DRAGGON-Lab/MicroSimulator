# Contributing

This page covers three jobs: changing an engine kernel that a contract holds, adding a theorem, and adding a contract for another kernel. [README.md](README.md) explains how the library is laid out and what it claims, [STYLE.md](STYLE.md) how the Lean is written, and [ROADMAP.md](ROADMAP.md) what is not yet proved.

## Changing a kernel that has a contract

Most changes to the engine need nothing here. A change to one of the kernels in the README's table does, because a contract names the function, its file, and its arguments, and the engine's tests compare what it computes with a fixture. This holds for CPU, Metal, and CUDA alike.

What to do depends on what changed:

| The change | What else changes |
| --- | --- |
| Faster code that computes the same thing: memory layout, launch configuration, fusing loops | Nothing. Run the specification test. |
| A renamed or moved function | The `sources` of the kernel's `Contract.lean`, and any docstring that names it. |
| A sum taken in another order, or with more terms in one chain | The count of roundings of that output in `Contract.lean`, if the new order takes more of them. The module's docstring says how they were counted. |
| Arguments added, removed, or reordered | The `arguments` of the contract, the fixture's `inputs` under `Oracle/`, and the branch of each backend's probe. |
| Different numbers: another stencil, limiter, stopping rule | `Spec.lean` first, then whatever `Bridge.lean` no longer proves, then the fixture. The other two backends have to change with it. |

Names are checked without a build of Lean or the engine, from the root of the repository:

```sh
python3 lean/scripts/check_engine_sources.py
```

It fails when a contract or a docstring names a file or a function that is not there. The same check runs on every pull request that touches `cpp/`.

Values are checked by the specification test of a build with the backend enabled:

```sh
ctest --test-dir build -R spec_conformance --output-on-failure
```

It prints each output's largest error as a share of its tolerance. A value outside the tolerance is a different computation and not rounding: the tolerance is the bound that rounding can reach. Widening a count to make a test pass hides the difference it found, so a larger count needs the argument for it in the docstring.

For CUDA, a machine without a GPU can compile the backend but not run this test. Run it on one that has a GPU before merging a change to `cpp/cuda/kernels/`, or start the `CUDA conformance` workflow where a runner is available.

When `Spec.lean`, `Contract.lean`, or a module under `Oracle/` changed, write the fixtures again and commit them with the change:

```sh
cd lean
lake exe oracle ../tests/spec
```

Fixtures are never edited by hand. If a merge or a rebase conflicts in `tests/spec/`, take either side and run the oracle again; what it writes follows from the Lean sources alone.

## Adding a theorem

A new module goes in the subsystem it is about, the lowest one that holds everything it imports, and at the level of what it states:

* a continuum equation, or a property of one that does not depend on the grid, under `Model/`;
* a discrete equation the engine solves, or a property of one, under `Scheme/`, in the group of the solver that solves it;
* the evaluable definition of a kernel, its bridge to a `Scheme`, and its contract, as the three modules of one directory under `Kernels/`;
* mathematics that does not mention the engine, such as a lemma of linear algebra a proof needed, under `Numerics/`;
* the layout of the engine's buffers, or what every contract shares, under `Engine/`.

A module that would have to import a subsystem after its own belongs in that later subsystem, or in `Coupling` when it is about two. Add it to its subsystem's root, such as `MicroSimulator/Flow.lean`, and add an `example` of each main theorem under `MicroSimulatorTest/`, so that a change to its statement breaks a test.

Lean checks proofs. It does not check that a definition says what was meant, which makes the definitions the part to review:

* Read the engine's source before stating anything about it. The CPU kernels are under `cpp/cpu/kernels/` and `cpp/core/`, the CUDA kernels under `cpp/cuda/kernels/`, and the Metal kernels under `cpp/metal/kernels/`. A difference between backends that is not rounding is a finding to raise, not a choice to make in the definition.
* Ask of every structure whether something senseless satisfies it. Mathlib gives a derivative of zero to a function that has none, so an equation in derivatives needs the smoothness of its fields beside it, and a condition on a boundary needs to be one on the field inside.
* Ask of every hypothesis whether anything satisfies it.
* Say in the docstring what is not proved. A statement that turns out to be false is reported with its counterexample and not weakened quietly.

## Adding a contract

A contract holds one kernel to its specification. It takes three modules in a directory of its own under `Kernels/`, such as `MicroSimulator/Flow/Kernels/Resolved/Momentum/`, and one under `Oracle/`:

* `Spec.lean`: the kernel as a definition that can be evaluated. It takes any `K` with the operations it uses, `[Sub K] [Mul K] …`, reads the kernel's own inputs (fields on faces or sites, masks as `Bool` fields, and the `Grid`), and follows the kernel's order of operations, branch for branch.
* `Bridge.lean`: over `ℝ`, the specification is the object of the `Scheme` module that proves things about this kernel, as `Flow.Kernels.Resolved.Momentum.Bridge` proves of `momentum` and `MomentumKernel`. Where no `Scheme` module covers the kernel, what the kernel is relied on for is proved here.
* `Contract.lean`: the specification on flat buffers, with a theorem that it is the specification at the index of every face or site (`Engine.Buffer` has the lemmas); the bound `B` of each output, the sum of the magnitudes of the terms that make it; and the `KernelContract`, with the function of each backend, its precision, its arguments and outputs in order, and the roundings of each output, counted in the module docstring.
* `Oracle/<Subsystem>/<Group>/<Name>.lean`: the fixture, from the shared cases of `Oracle/Flow/Cases.lean`, with inputs that reach every branch, including values on faces and sites the kernel should not read. It refuses a case that fails the conditions the theorems assume.

Then add the three modules to the subsystem's root, the fixture to `fixtures` in `Oracle/Main.lean`, the kernel to the README's table, and a branch for it to the probe of each backend: `cpp/cpu/cpu_kernel_probe.cpp`, `cpp/metal/metal_flow.mm` (`FlowSolver::probe`), and `cpp/cuda/cuda_flow.cu` (`probe_flow_kernel`). A probe calls the code the solver runs. Host code that every backend shares, such as the length of a time step, has a contract that names the CPU's function alone.

Before opening the pull request, break the kernel on purpose on each backend at hand, in a way that changes its meaning, and see the test fail. A tolerance that lets a wrong kernel through is the one fault a passing test does not show. An error of one percent in a rotation, for instance, is invisible to a case whose rods hardly turn.

### A solve

No count of roundings bounds the answer of an iterative solve; its stopping test does. The contract of a solve has the same modules and differs in what they state:

* `Spec.lean` states the system the solve is handed, the residual its stopping test measures, and an exact answer where there is a closed form.
* `Bridge.lean` proves that an answer whose residual passes the stopping test is within a stated bound of the exact one, in constants of the operators that the theorem takes as hypotheses. A bound that some residual attains is better than one built from separate bounds of the blocks, which can exceed it by orders of magnitude.
* `Contract.lean` counts the roundings of the stopping test and of the answer's last rounding, and gives each output an *allowance*: the theorem's bound at the case's tolerance, widened by those roundings.
* The oracle finds the exact answer, checks over `ℚ` that its residual vanishes, and checks each constant by a factorization in exact arithmetic.

The test then requires `|computed − exact| ≤ γ_k B + a` for the allowance `a`. A change that refinement corrects leaves the answer within its allowance, so a solve's contract is tried with faults its stopping test does not undo.

## Checks

```sh
cd lean
lake build --wfail Numerics MicroSimulator MicroSimulatorTest Oracle   # no warnings, no sorry
lake lint
lake env lean scripts/check_axioms.lean       # nothing beyond Lean's three axioms
scripts/check_root_imports.sh                 # every module is in a root
python3 scripts/check_layering.py             # every import goes down the layers
python3 scripts/check_engine_sources.py       # every engine file and function named exists
lake exe oracle ../tests/spec                 # leaves git clean, or the fixtures are committed
```

Continuous integration runs the same checks. `pre-commit run --all-files` covers formatting, and skips files git does not track, so stage new ones first.

## Traps

* **Sums of integrals need parentheses.** `∫ x in A, f x + ∫ x in B, g x` puts the second integral inside the first. Write `(∫ x in A, f x) + ∫ x in B, g x`.
* **Imports are narrow and named.** The library uses Lean's `module` system, and a lemma is unavailable until the Mathlib file that holds it is imported. Find the file with `grep -rn "theorem <name>" .lake/packages/mathlib/Mathlib`.
* **Names move.** Mathlib deprecates freely. A deprecation warning names the replacement.
* **Unused section variables are an error of style.** Where a theorem does not use a `[Fintype ι]` or `[DecidableEq ι]` in scope, put `omit [Fintype ι] in` before its docstring, or use `classical` in the proof.
* **Names of fields and definitions hold no underscore**: `gMax`, `ζAlong`. Theorem names do.
* **Lines are at most 100 characters**, docstrings included.
* **`nlinarith` needs the products.** Give it the two or three products the argument turns on as terms; it rarely finds a product of three factors alone.
* **`simp only` that unfolds a structure-valued definition can crash the compiler.** State the unfolded goal with `change` instead.
* **`π` is a token once `Real` is open.** A variable needs another letter.
