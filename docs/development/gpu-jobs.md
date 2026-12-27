# Running on an NVIDIA GPU

The CUDA backend can be compiled without an NVIDIA GPU, but its results can be checked and its speed measured only on one. [`scripts/gpu.py`](../../scripts/gpu.py) runs a command on such a GPU against the source in your worktree. It submits the command as a job to [C3](https://docs.cthree.cloud/), which finds a machine, runs the job in a container and bills the seconds it ran. There is no server to keep, so nothing costs money between jobs.

```console
scripts/gpu.py nvidia-smi
scripts/gpu.py --keep build/report scripts/run_cuda_conformance.sh build/report
```

The output appears as the job prints it, and the exit status is that of the command, so a person at a terminal and a coding agent use it in the same way. Setting up takes an account with credit at [cthree.cloud](https://cthree.cloud) and the [`c3` command](https://docs.cthree.cloud/), signed in with `c3 login`.

## What a job sees

A job gets the worktree as it is, uncommitted and untracked files included and ignored files left out. Uncommitted work is wrapped in a commit that no branch names, so the conformance scripts find the clean checkout they require. Their evidence then records that commit, which exists only in your repository: commit before collecting evidence that others should be able to trace. The history comes along, so a job can also check out and build an earlier commit to compare with.

The source goes to C3 as a file of the job, and nothing is pushed to GitHub. When the job ends, the script deletes the job's files and C3's record of the upload, except after `--detach`. They can then no longer be listed or used, but C3 does not promise to erase the bytes it stored. Files that git does not ignore are sent, so keep secrets in ignored ones.

The container is NVIDIA's image for CUDA 12.8.1, the one the [compile check](../../environments/cuda/README.md#compile-check) uses, with CMake, Ninja, git and uv added when the job starts. Its root cannot be written, so `apt-get` does not work. Jobs have no system privileges either, and NVIDIA's Compute Sanitizer cannot start its target without them. Every job starts from a fresh checkout and builds from nothing. To save time and money, do several things in one job rather than one thing in several:

```console
scripts/gpu.py bash -c 'cmake --preset cuda-debug && cmake --build --preset cuda-debug && ctest --preset cuda-debug -R contact'
```

The arguments after the options are the command and are not read by a shell, which is why this one calls `bash -c`.

## Results

`--keep` names a file or directory of the worktree to bring back, and may be given more than once. Everything a job kept arrives under `build/gpu/<job>/artifacts/`, beside `output.log`, which holds exactly what the command printed. What a command had written is kept when it fails too, but not when it runs out of time.

## Time and money

A job is billed from the start of its script, at the rate that `c3 list --all` shows for its hardware. Waiting for a machine is free and usually takes a few minutes. `--time` limits how long a job may run, one hour unless you say otherwise, and C3 sets aside the credit for all of it until the job ends. `c3 balance` shows what is left.

Interrupting `scripts/gpu.py`, or closing its terminal, stops the job. While the source is still being sent, which takes a minute or two, the script first waits for C3 to name the job and then stops it. With `--detach` it prints the job's id and returns, and the job runs on without it. Follow, fetch, or stop such a job with `c3 job logs`, `c3 job pull`, and `c3 job stop`.

## Choosing hardware

`--hardware` takes a profile from `c3 list --all`. The default, `l40s-d-16x96`, is one L40S with 48 GB of memory and 16 processor cores, which keep compilation short. `h100-80gb` and `a100-80gb-pcie` have more memory and bandwidth. C3 has no profile with two GPUs.

Jobs run beside each other, each on a machine of its own, so one never disturbs another's timings. Two jobs may still land on different machines. Compare two builds inside one job, in alternation, and name an exact profile rather than a class such as `l40`, which covers more than one GPU.
