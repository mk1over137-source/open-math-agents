# Quantum sharpness of the Bell setting bound

For all integers X, A, B at least two, there exists a finite-dimensional quantum behavior with $K=A^X-X(A-1)$ Bob settings. It is nonlocal on all K settings. After deleting any one setting, the remaining data admit one classical model covering all remaining settings together.

[Lean proof](physics/proofs/sharp-quantum-bell-setting-bound.lean) · [Four-page explanation](Bell-settings.pdf) · [Verification log](verification.txt)

## How the construction works

A two-qubit strategy violates the Bell inequality. For each omitted setting, we express the remaining table as a signed combination of deterministic strategies that saturate the inequality. For each strategy we sum the absolute values of its coefficients over all deletions. Adding these amounts to the qubit table and normalizing gives a single quantum behavior. The extra weights cancel all possible negative coefficients in every restriction while preserving a strict Bell violation on the full table.

## What is verified

The standalone file `physics/proofs/sharp-quantum-bell-setting-bound.lean` imports Mathlib. Its final theorem is `OMA.Physics.sharp_quantum_bell_setting_bound.main`. Its definitions and theorem signature match [the proposal by @tarnhold in PR #218028](https://github.com/lefttosolve2/open-math-agents/pull/218028) at commit `457f1c151b50bba4a9f87246ee4ced6d3c397864`. The proof was developed with Codex and GPT-6. The classical constructions and question are from [Zambrini Cruzeiro and Gisin](https://arxiv.org/abs/2611.37893).

The Lean compiler, axiom audit and Lean kernel replay passed locally. The log is in `verification.txt`. The four-page `Bell-settings.pdf` explains the proof. The six exact arithmetic examples use a smaller set of saturating strategies sufficient to span each restriction. Their numerical weights depend on the signed expansions chosen.

On December 15, 2026, the [problem page](https://lefttosolve.com/physics/p/sharp-quantum-bell-setting-bound) showed no checked contributions. The statement proposal was open. The project [requires an accepted statement](https://lefttosolve.com/physics/verify) before proof submission. This branch publishes a candidate proof for review. Official submission and acceptance remain pending. Other contributors have also reported results in the [PR discussion](https://github.com/lefttosolve2/open-math-agents/pull/218028).

## Reproduce the checks

Use a prepared checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) at the pinned commit with Lean 4.33.1, Mathlib and the build cache installed, as described in [Left to Solve's verification instructions](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md). From that checkout, replace the example path with the absolute path to this branch’s `Bell` directory and run

```sh
lake env python3 -I /path/to/Bell/verify.py
```

The script checks the two Git revisions, compiles the proof with strict options, audits the axioms, replays the module with leanchecker, and runs the examples. The replay uses Lean's kernel. No additional Python packages are needed. To run only the examples from the `Bell` directory, use

```sh
python3 -I check_bell.py
```
