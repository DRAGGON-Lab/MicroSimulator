# Contributing

This page covers changing a kernel that the worked examples test, adding a theorem, and adding a worked example. [README.md](README.md) explains how the library is laid out and what it claims, [STYLE.md](STYLE.md) how the Lean is written, and [ROADMAP.md](ROADMAP.md) what is open.

## Changing an engine kernel

Most changes to the engine need nothing here, including changes to the kernels that the worked examples test. Faster code that computes the same quantity has only to pass the test, which needs no Lean:

```sh
ctest --test-dir build -R worked_examples --output-on-failure
```

The test prints, for each kernel on each backend, its largest error as a share of what is allowed. An error beyond that is larger than rounding explains, and means that the kernel computes a different quantity.

If a kernel is renamed, or its arguments change, update its entry in the table of `tests/conformance/worked_examples_test.cpp` and its branch in each backend's probe, and its name in `tests/conformance/kernel_coverage.json`. If it adds up its terms in longer chains, the number of roundings in its entry may have to grow. Work that number out from the code and not from the error, because a number raised until the test passes hides whatever the test found.

If a kernel is meant to compute a different quantity, such as a new stencil or limiter, change the definition in Lean first. The theorems that no longer hold will fail to compile. Then write the examples again and commit them with the change:

```sh
cd lean
lake exe write_examples ../tests/examples
```

The files are never edited by hand. If a merge conflicts in `tests/examples/`, take either side and write them again.

A machine without an NVIDIA GPU can compile the CUDA backend but not run its tests. Run the test on one that has a GPU before merging a change to `cpp/cuda/kernels/`, or start the `CUDA conformance` workflow where a runner is available.

A new kernel is best developed against the examples from the start. Add its entry and its probe first, as [below](#adding-a-worked-example), and let the test say which values are still wrong.

## Adding a theorem

Put it in the file of the quantity it is about. A new topic gets a new file, in the first directory of the README's list that can import what it needs, and a line in that directory's root. State what is true of the quantity, and leave out how the engine computes it: no names of kernels or of engine files, and no buffers, precisions, or backends.

Lean checks proofs, but it does not check that a definition says what was meant. The definitions are therefore the part to review. Ask whether something senseless satisfies them: Mathlib gives a derivative of zero to a function that has none, for example, so an equation in derivatives needs its fields to be smooth. Ask also whether anything satisfies the hypotheses of a theorem, and if that is not plain, add a case that does to [`MicroSimulatorTest/Hypotheses.lean`](MicroSimulatorTest/Hypotheses.lean). If a statement turns out to be false, report the counterexample and do not quietly weaken the statement.

## Adding a worked example

A definition can be evaluated if it takes any field `K` and is not `noncomputable`. Where it needs a square root, it takes the root as an argument, and its examples use inputs whose roots are rational.

1. At the end of the quantity's file, add a list of `Example`s on the grids of [`Grid/Examples.lean`](MicroSimulator/Grid/Examples.lean). Each gives its inputs and its answers by names a reader of the mathematics would use.
2. Give every answer its *scale*, which is how large rounding errors can be. For a matrix product it is `productScale` of the matrix's parts. For anything else, evaluate the definition on `Rounded` numbers, which keep track of it.
3. Add the list to `files` in [`WriteExamples.lean`](WriteExamples.lean), and write the files.
4. Add an entry to the table in `tests/conformance/worked_examples_test.cpp`, and a branch to the probe of each backend that has the kernel: `cpp/cpu/cpu_kernel_probe.cpp`, `cpp/metal/metal_flow.mm`, and `cpp/cuda/cuda_flow.cu`. Where the engine runs the kernel through an interface that every backend has, one probe in `tests/conformance/step_probes.cpp` serves them all. A probe calls the code that the solver runs.
5. Name the kernels under the probe in `tests/conformance/kernel_coverage.json`, and take the quantity off its list of those without examples.

The answer of an iterative solve depends on when it stops, so a solve is tested in another way. Its example gives the equations, and the test puts the computed answer into them and checks that what is left over is within the tolerance the solve was asked for.

Before relying on a new example, break the kernel on purpose and see the test fail, on each backend at hand. Try the mistakes that are easy to make: a wrong sign, a neighbor on the wrong side, a wall treated as open fluid. If one passes, no example reaches it, and another input is needed.

## Checks

```sh
cd lean
lake build --wfail MicroSimulator MicroSimulatorTest write_examples check_model   # no warnings, no sorry
lake lint
lake env lean scripts/check_axioms.lean        # nothing beyond Lean's three axioms
scripts/check_root_imports.sh                  # every module is in a root
python3 scripts/check_layering.py              # every import goes down the list
lake exe write_examples ../tests/examples      # leaves git clean, or commit what changed
scripts/check_example_models.sh                # the same for the verdicts on the example models
```

Continuous integration runs the same checks. `pre-commit run --all-files` covers formatting, and the list of kernels, and skips files git does not track, so stage new ones first.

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
