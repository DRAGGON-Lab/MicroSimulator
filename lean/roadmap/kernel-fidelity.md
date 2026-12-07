# Kernel fidelity

**Kind:** review. **Size:** medium, in four parts that can be taken separately.

## Claim

Every module under `MicroSimulator/Scheme/` states what a kernel computes, and its docstring names the function and the files of the three backends. Lean checks the proofs about those definitions. Nothing checks that a definition is the kernel's arithmetic: each was written by reading the source once.

This package reads them again. For each `Scheme` definition it finds the function on each backend and compares them term by term: the branches and their order, the constants, the signs, which argument is which, what happens at the ends of the grid, and what a guard returns. It changes no file. Its product is a list of differences.

## Parts

| Part | Modules |
| --- | --- |
| flow | `Scheme/Flow/*`, `Scheme/Lattice` |
| transport | `Scheme/Transport/*`, `Scheme/Exchange`, `Scheme/Uptake`, `Scheme/Deposition` |
| contact | `Scheme/Contact/*` |
| cells | `Scheme/GrowthStep`, `Scheme/Interpolation`, `Scheme/Solve/Descent` |

## Engine source

Each module's docstring ends with the sentence "The engine computes …", which names the function and its files under `cpp/`. Where a file or function it names does not exist, that is the first finding.

## What to deliver

A report with one entry per definition, in this form:

* the Lean definition, by module and name;
* the function it mirrors and the file and lines read on each of the three backends;
* **same**, or the difference, stated exactly: what the kernel computes and what the Lean says;
* for a difference, whether a theorem of the module depends on it.

Differences that are only rounding (a tolerance where the Lean tests against zero, a fused multiply, binary32 constants such as `18.849556` for `6π`) are listed once per module as such and not as findings. A difference between two backends is a finding even where the Lean matches one of them.

After the entries, a short list of what the kernel does that the module does not state at all.

## Owns

Nothing. No file is created or changed.

## Risk

The reviewer has the Lean in front of it and will tend to read the kernel as agreeing. Read the kernel first, write down what it computes, and only then open the Lean definition.
