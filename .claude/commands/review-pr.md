---
description: Review a pull request for drift between the parts of MicroSimulator that must agree, and for overbuilt code
argument-hint: <number> [post]
allowed-tools: Read, Grep, Glob, Agent, Bash(gh pr view:*), Bash(gh pr diff:*), mcp__github_inline_comment__create_inline_comment
---

Review pull request $ARGUMENTS of this repository. Read it with `gh pr view` and `gh pr diff`. The working tree is its head commit, so read the files the diff touches in full, and the code they must agree with.

Look for two things and nothing else. Bugs, style, naming, tests and the wording of comments are out of scope, even when you notice them.

## Drift

The parts of the repository that compute or describe the same thing have to agree after the change.

**Critical.** The Lean library in `lean/` defines the quantities that the CPU, Metal and CUDA backends compute, and the backends compute the same quantity as each other. Report a change on one side that the other side does not follow: a formula, a constant, a boundary or wall rule, or the order or layout of arguments shared with a kernel. Compare `cpp/cpu/`, `cpp/metal/kernels/` and `cpp/cuda/kernels/` with each other and with the Lean definition. CI compiles CUDA but never runs it, so a CUDA kernel that differs from Metal is caught only here. Differences that the hardware requires, such as thread indexing or memory spaces, are not drift.

A formula can match while its inputs do not. For each definition or kernel the change adds or alters, follow every input back to where each side computes it, and confirm that both mean the same quantity at the same moment.

**Important.** The Model and Run documents in `spec/` against the Python, Rust, Node and TypeScript front ends that read them. Pages in `docs/` against the code they describe.

## Overbuilt code

Code that the change adds and that is larger than its job:

- A wrapper, option, interface, template parameter or callback that has a single caller.
- A check, fallback or recovery for a state that cannot happen.

Speed is a reason for a GPU kernel to be written out by hand, so do not report that.

## What to post

A finding is posted only with its evidence. For drift, quote both sides, with their paths and lines. For a layer, name its only caller. For a defensive check, show why the state cannot happen. If you cannot show it, or you are not sure after reading the code, drop it. Usually nothing is posted, and that is the expected result.

Drop a finding that the change did not cause, and one that `.review-comments.jsonl` already raises on the same line. That file lists the inline comments already on the pull request. If it is missing, there are none.

Only if the arguments include `post`, post each finding with `mcp__github_inline_comment__create_inline_comment`, `confirmed: true`, on its line in the new version of the file. Lead with the problem in one sentence, then the evidence, then the fix. Critical drift first. Post nothing else: no summary, no praise. Without `post`, print the comments you would post, with their paths and lines, or say that there are none.
