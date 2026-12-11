# Contributing

The library grows one *package* at a time. [ROADMAP.md](ROADMAP.md) lists what is not yet proved, and each open package has a file in [roadmap/](roadmap/) that states it completely: what is claimed, where the engine computes it, the Lean statement, and how to tell that it is done. This page is how a package is taken and finished, by a person or by an agent. [STYLE.md](STYLE.md) is how the Lean is written.

## The contract

A package's **Statement** section is a Lean module with every definition and every main theorem written out. Its **Acceptance** section is a test file of `example : <statement> := <theorem>` lines. The test file builds only if each theorem has exactly the stated type, so the two together fix what is delivered.

1. **The acceptance file is copied from the package verbatim, and it builds.** Definitions and the statements of the main theorems are as the package gives them. Helper lemmas may be added freely.
2. **A statement that is false, or that cannot be proved as written, is reported and not weakened.** Stop and say what was found: a counterexample, or the exact hypothesis that is missing and why the proof needs it. A definition that does not match the kernel it mirrors is reported the same way.
3. **No `sorry`, no new `axiom`, no `native_decide`, and no linter turned off.**
4. **A package creates only the files it owns.** It does not edit a root, `README.md`, `ROADMAP.md`, the package files, or another module. A lemma that belongs in an existing module goes in the package's own file, with a note in the report.
5. **Work is committed on the package's own branch and never pushed.** A commit subject is imperative and at most 72 characters, and a commit carries no attribution line.

A *correction* package changes an existing module that a review found untrue of its kernel; it owns that module, keeps the names of its theorems, and reports every signature it had to change. A *discovery* package has no fixed statement. It delivers a module of definitions that mirror a kernel, with the properties that could be proved, and a report of what else should be stated. A *review* delivers a list of places where a module and its kernel disagree, and changes nothing: the reviewer reads each kernel and writes down what it computes before opening the Lean definition, compares the three backends, and separates differences of rounding from real ones. Every `Scheme` module has had one.

## Where a module goes

[STYLE.md](STYLE.md) gives the layout. A new module goes in the subsystem it is about, the lowest one that holds everything it imports, and at the level of what it states:

* a continuum equation, or a property of one that does not depend on the grid, under `Model/`;
* a discrete equation the engine solves, or a property of one, under `Scheme/`, in the group of the solver that solves it;
* the evaluable definition of a kernel, its bridge to a `Scheme`, and its contract, as the three modules of one directory under `Kernels/`;
* mathematics that does not mention the engine, such as a lemma of linear algebra a proof needed, under `Numerics/`;
* the layout of the engine's buffers, or what every contract shares, under `Engine/`.

A module that would have to import a subsystem after its own belongs in that later subsystem, or in `Coupling` when it is about two.

## Working on a package

A package is worked on in its own git worktree, which already holds a built copy of Mathlib under `lean/.lake`. Nothing is downloaded.

```sh
cd lean
lake build MicroSimulator.Flow.Scheme.Drift MicroSimulatorTest   # the package's module, and every test
lake exe runLinter MicroSimulator.Flow.Scheme.Drift              # the environment linters, on one module
python3 scripts/check_layering.py                                # every import goes down the layers
```

`lake build` reports style problems as warnings; a package is done with none. The test library takes every file under `MicroSimulatorTest/`, so an acceptance file needs no registration. It imports the package's module by name, not the root `MicroSimulator`, because the roots are extended only when a package is integrated.

A new module is not in its subsystem's root, so the build does not show a name it shares with another module. Before finishing, check a scratch file outside the repository that holds `import MicroSimulator` and an import of the new module, with `lake env lean`; it fails on a clash.

Read the engine source the package names before proving anything. The CPU kernels are under `cpp/cpu/kernels/` and `cpp/core/`, the CUDA kernels under `cpp/cuda/kernels/`, and the Metal kernels under `cpp/metal/kernels/`; a function does not always have the same name on all three, so find it with `grep -rn` and name what is there. Each `Scheme` definition mirrors one function, with its branches in the kernel's order, and the three backends are compared: where they differ, that is a finding to report.

## A kernel contract

A *contract* package holds one kernel of the engine to the specification. Its kernel has a directory under the `Kernels/` of its subsystem, in the group of the engine's solver that runs it, such as `MicroSimulator/Flow/Kernels/Resolved/Momentum/`. The package owns these files, each new, and edits no other library module:

* `Spec.lean`: the kernel as a definition that can be evaluated. It takes any `K` with the operations it uses, `[Sub K] [Mul K] …`, reads the kernel's own inputs (fields on faces or sites, masks as `Bool` fields, and the `Grid`), and follows the kernel's order of operations, branch for branch. Where the three backends differ beyond rounding, that is a finding to report, not a choice to make.
* `Bridge.lean`: over `ℝ`, the specification is the object of the `Scheme` module that proves things about this kernel, as `Flow.Kernels.Resolved.Momentum.Bridge` proves of `momentum` and `MomentumKernel`, so those theorems are about the specification. Where no `Scheme` module covers the kernel, the properties the kernel is relied on for are proved here instead.
* `Contract.lean`: the specification on flat buffers, with a theorem that it is the specification at the index of every face or site (`Engine.Buffer` has the lemmas); the bound `B` of each output, the sum of the magnitudes of the terms that make it; and the `KernelContract`, with the function of each backend, its precision, the arguments and outputs in the kernel's order, and the roundings of each output, counted in the module docstring.
* `Oracle/<Subsystem>/<Group>/<Name>.lean`: the fixture, from the shared cases of `Oracle/Flow/Cases.lean`, with inputs that exercise every branch, including values on faces and sites the kernel should not read. It refuses a case that fails the conditions the theorems assume.

A contract of host code that every backend shares, such as the length of a time step, names only the CPU's function, and only the CPU's probe runs it.

It also adds one line to each shared list: the fixture to `fixtures` in `Oracle/Main.lean`, and a branch for the kernel to the probe of each backend, `cpp/cpu/cpu_kernel_probe.cpp`, `cpp/metal/metal_flow.mm` (`FlowSolver::probe`), and `cpp/cuda/cuda_flow.cu` (`probe_flow_kernel`). The CPU branch calls the function the CPU's solver calls; where that is a method that reads the system's own buffers, it becomes a free function the method calls, with nothing else changed. The integrator adds the root imports and the kernel to the README's table.

A contract package is done when:

1. `lake build`, `lake test`, and `lake build oracle` pass with no warning, `scripts/check_layering.py` passes, with the new modules imported by a scratch file alongside `import MicroSimulator`;
2. `lake exe oracle ../tests/spec` writes the fixture, and `python3 scripts/check_engine_sources.py` passes;
3. in a Metal build of the engine, `microsimulator_spec_conformance_test tests/spec` passes on the CPU and Metal, and the whole native suite passes;
4. a deliberate change to the kernel's semantics on one backend, such as a wall's ghost value, makes the test fail, and is reverted;
5. the report gives the largest error of each backend as a share of its tolerance, and anything in the kernels that the specification had to choose between.

CUDA cannot run on this machine. The integrator compiles it, and `cuda-conformance` runs it on a GPU.

## A solve contract

An iterative solve is held to the specification as a kernel is, with one difference: no count of roundings bounds an iterate, and what bounds the answer is the solve's stopping test. A *solve contract* owns the same four files and adds a branch to the same probes, and differs in what it states:

* the `Spec` module states the system the solve is handed, the residual its stopping test measures, and an exact answer for the cases of its fixture, such as `DiscretePoiseuille` on the grid;
* the `Bridge` module proves that an answer whose residual passes the stopping test is within a stated bound of the exact one, for the residual and the norm the engine's test uses. The bound is in constants of the operators, such as a lower bound of the least singular value of the system's matrix, which the theorem takes as hypotheses. A bound that a residual can attain is preferred to one built from separate bounds of the blocks, which can exceed it by orders of magnitude;
* the `Contract` module counts the roundings of the stopping test itself and of the answer's last rounding, and gives each output's *allowance*: the theorem's bound at the tolerance the case asks for, widened by those roundings;
* the oracle checks the hypotheses on each case: that the exact answer's residual vanishes, exactly over `ℚ`, and that each constant holds, by a factorization in exact arithmetic of the matrix it bounds. It refuses a case that fails one, and writes the allowance with each value.

A case's output may give an allowance for each value, `allowances` of `Case`, and the engine's test then requires `|computed - exact| ≤ γ_k B + a`. The probe runs the engine's own solve, refinement and stopping test included, with the backend's own inner solve; host code that every backend shares, such as a probe that assembles the system, goes in a header of `cpp/core/` that each backend's probe calls. Point 4 of the definition of done is met by a change to the backend's solve or to an operator it applies that its stopping test does not undo: a change that the refinement corrects leaves the answer within its allowance, and the report says so.

## What a report says

* **Done**, with the commit, the files created, and the output of the two commands above; or **blocked**, with what was found.
* Every helper lemma that would be better placed in an existing module.
* Anything in the engine source that the package did not expect.

## Integration

The integrator checks a finished package before it joins the library:

1. the acceptance file is identical to the package's;
2. with the module added to its subsystem's root, `lake build`, `lake lint`, and `lake test` pass, `scripts/check_root_imports.sh` finds every module imported, `scripts/check_layering.py` finds every import going down the layers, and `scripts/check_engine_sources.py` finds every engine file a docstring names, holding the function it names;
3. where a `Spec` or `Contract` module changed, `lake exe oracle ../tests/spec` leaves the committed fixtures unchanged, or the changed fixtures are committed with it and the engine's `spec_conformance` test passes on every backend at hand;
4. the new files hold no `sorry`, `axiom`, `native_decide`, or `set_option`, and `#print axioms` on each main theorem shows `propext`, `Classical.choice`, and `Quot.sound` at most;
5. the definitions mean what the package says. A proof is checked by Lean and a definition is not, so each `Scheme` definition is read against its kernel a second time, by a reader who has not seen the proof;
6. `pre-commit run --all-files` passes with the new files staged, since the hooks skip a file git does not yet track;
7. the README's status reflects the result, a contracted kernel joins its table of kernels, and the package's file and its row in the roadmap are removed.

A check that fails stops the integration. The checks are run so that a failure cannot be passed over: each one's exit status decides, not a reading of its output.

## Traps

* **Sums of integrals need parentheses.** `∫ x in A, f x + ∫ x in B, g x` puts the second integral inside the first. Write `(∫ x in A, f x) + ∫ x in B, g x`.
* **Imports are narrow and named.** The library uses Lean's `module` system, and a lemma is unavailable until the Mathlib file that holds it is imported. Find the file with `grep -rn "theorem <name>" .lake/packages/mathlib/Mathlib`.
* **Names move.** Mathlib deprecates freely: `Finset.sum_div` lives in `Mathlib.Algebra.BigOperators.Field`, `push_neg` is `push Not`, `Set.diff_subset` is `Set.sdiff_subset`. A deprecation warning names the replacement.
* **Unused section variables are an error of style.** Where a theorem does not use a `[Fintype ι]` or `[DecidableEq ι]` in scope, put `omit [Fintype ι] in` before its docstring, or use `classical` in the proof.
* **Names of fields and definitions hold no underscore**: `gMax`, `ζAlong`. Theorem names do.
* **Lines are at most 100 characters**, docstrings included.
* **`nlinarith` needs the products.** Give it the two or three products the argument turns on as terms; it rarely finds a product of three factors alone.
* **`simp only` that unfolds a structure-valued definition can crash the compiler.** State the unfolded goal with `change` instead.
* **`π` is a token once `Real` is open.** A variable needs another letter.
