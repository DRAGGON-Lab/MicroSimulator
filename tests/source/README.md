# Models as programs

Each model here is written as the program that states it, in Python, C++, Rust, and TypeScript. The [TypeScript model API](../../typescript/README.md#a-model-as-source-text) writes the programs, and the test suite of each language runs its own and holds the model it builds to the model the program was written from:

| Language | Test |
| --- | --- |
| Python | [`python/tests/test_generated_sources.py`](../../python/tests/test_generated_sources.py) |
| C++ | [`tests/cpp/generated_sources_test.cpp`](../cpp/generated_sources_test.cpp) |
| Rust | [`rust/tests/generated.rs`](../../rust/tests/generated.rs) |
| TypeScript | [`typescript/tests/source.test.ts`](../../typescript/tests/source.test.ts) |

The models are fixtures of [`spec/v1alpha1/examples`](../../spec/v1alpha1/examples), and `everything.model.json`, which states a little of everything a builder can.

The files are written by a program and are not edited by hand:

```console
pnpm --dir typescript sources
```

A test of the TypeScript package fails when a file differs from what the models give.
