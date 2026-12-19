# Lean verification of "Voting Rules and the Predictability of the Winner from a Sample of Votes"

This repository contains a formal verification, in Lean 4 with Mathlib, of all theorems,
propositions and the corollary of the paper *Voting Rules and the Predictability of the Winner from a Sample of Votes* (Toyotaka Sakai, 2026).

| Paper | Lean statement | Lean proof | Status |
|---|---|---|---|
| Theorem 1(a) | `Theorem1a` | `theorem1a` | verified |
| Theorem 1(b) | `Theorem1b` | `theorem1b` | verified |
| Theorem 1, last sentence (`d*` attains the maxima) | `Theorem1_dstar` | `theorem1_dstar` | verified |
| Theorem 2(a) | `Theorem2a` | `theorem2a` | verified |
| Theorem 2(b) | `Theorem2b_given_LLT` | `theorem2b_given_LLT` | verified, assuming the local limit theorem |
| Proposition 1 | `Proposition1` | `proposition1` | verified |
| Proposition 2 | `Proposition2` | `proposition2` | verified |
| Proposition 3(a), (b) | `Proposition3_given_BE` | `proposition3_given_BE` | verified, assuming the Berry–Esseen inequality |
| Corollary 1 (limits of the accuracy in Proposition 3(a)) | `Corollary3_given_BE` | `corollary3_given_BE` | verified, assuming the Berry–Esseen inequality |

All statements are in one file, [`Paper/Statements.lean`](Paper/Statements.lean). Each definition
there names the section of the paper it comes from. The proofs are in the other files of `Paper/`.

## Versions

- Lean `v4.37.0` (file `lean-toolchain`)
- Mathlib `v4.37.0`, commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` (file `lake-manifest.json`)

## How to check

1. Install Lean's version manager `elan`: <https://lean-lang.org/install/>. It reads
   `lean-toolchain` and installs the right version of Lean.
2. In this folder, download the compiled Mathlib and build the project:
   ```
   lake exe cache get
   lake build
   ```
   `lake build` succeeds only if every proof is accepted by Lean.
3. Check that each proof proves its statement and uses only the standard axioms:
   ```
   lake env lean Verify.lean
   ```
   Every line of the output must read
   `'Paper.…' depends on axioms: [propext, Classical.choice, Quot.sound]`.
   An unproved step (`sorry`) would appear as the axiom `sorryAx`, and compiled evaluation
   (`native_decide`) as an axiom of its own.

### Full check, with a second checker

`bash check.sh` does all of the above and more:

- It checks that `Paper/Statements.lean` and `results.txt` are, byte for byte, the files whose
  SHA-256 hashes are in `approved.sha256`. The author of the paper approved these statements.
- It checks that `Paper/Statements.lean` imports nothing but Mathlib, so that no definition used in
  a statement can be hidden in a proof file.
- It rechecks all proofs, and everything they use, with nanoda, a type checker for Lean written
  independently in Rust.

It prints `RESULT: PASS (9 results)` on success. It needs two programs on the `PATH`:

| Name used by `check.sh` | Source | Commit used |
|---|---|---|
| `leanexport` | <https://github.com/leanprover/lean4export>, built with `lake build` (binary `.lake/build/bin/lean4export`) | `26cd00e9c7aee06dffe313226ada0edafb58a717` |
| `nanoda_bin` | <https://github.com/ammkrn/nanoda_lib>, built with `cargo build --release` (binary `target/release/nanoda_bin`) | `7aa17cf6d5aca6a298db935f5a317076db2d1e25` |

The workflow in `.github/workflows/lean.yml` runs these steps.

## Assumptions

Two results are proved under a classical theorem of probability that Mathlib does not contain.
The theorem is stated in `Paper/Statements.lean` as a proposition (not as an `axiom`), and the
verified statement is an implication: *if the theorem holds, then the result holds*. Lean does not
check the assumption itself.

- `LocalLimitTheorem` (used for Theorem 2(b)): for i.i.d. variables with values `-1`, `0`, `1` with
  probabilities `a`, `c`, `b`, all positive, and mean `0`, and for every integer `j`,
  `√(a+b) · √m · ℙ(S_m = j) → 1/√(2π)` as `m → ∞`. Source: R. Durrett, *Probability: Theory and
  Examples*, 5th ed. (version of January 11, 2019), Theorem 3.5.3.
- `BerryEsseen` (used for Proposition 3 and Corollary 1): there is a constant `C` such that, for independent
  `K ~ Bin(a, p)` and `L ~ Bin(b, p)` with `a + b > 0` and `0 < p < 1`, and for all real `z`,
  `|ℙ(K − L ≤ z) − Φ((z − (a−b)p)/σ)| ≤ C · (a+b) p(1−p) ((1−p)² + p²) / σ³`,
  where `σ = √((a+b) p (1−p))`. Source: I. Tyurin, *New estimates of the convergence rate in the
  Lyapunov theorem*, arXiv:0912.0726v1 (2009), inequality (1) and Theorem 7. Only the existence of
  `C` is assumed, so the result does not depend on its value.

Each assumption is a special case of the cited theorem. This was checked by hand, not by Lean.

## How the paper is read in Lean

Lean checks the statements as written. Whether they say the same as the paper must be checked by
reading `Paper/Statements.lean`. The following choices were made.

- A list of votes `x ∈ {-1,1}^n` is a function `Fin n → SignType` with no zero entry (`Votes n`).
  A seen list `y ∈ {-1,0,1}^n` is any function `Fin n → SignType` (`Seen n`); `0` means not seen.
  Voters are numbered from `0`.
- `ℙ(Y = y | X = x)` is the product over voters of `p` if `y_i = x_i`, `1 − p` if `y_i = 0`,
  and `0` otherwise (`condProb`), which expresses that each vote is seen independently with
  probability `p`.
- `V_p(f, μ)` and `V_p(f)` are written as the greatest elements (`IsGreatest`) of the sets of values
  over all forecasts (`predSet`, `guarSet`). Every statement asserts that these maxima exist.
- In Theorem 1(a), the equality condition reads: `f = M_n` at every `x` with `μ(x) > 0`, or
  `f = −M_n` at every such `x`.
- In the last sentence of Theorem 1, `μ` ranges over symmetric distributions.
- In Proposition 2(a), the approximate values in the paper are replaced by the exact values
  `67897327/80000000` and `825592343/1000000000`, computed by Lean's kernel (`decide +kernel`).
- Limits as odd `n → ∞` are taken along `n = 2m + 1`, `m → ∞`.
- In Proposition 3, the margin `t` is `|x_1 + ⋯ + x_n|`, `Φ` is the distribution function of
  Mathlib's standard normal distribution, and `μ_n` is the uniform distribution on `{-1,1}^n`.
- In Corollary 1, the lists `x_n` form a sequence indexed by `m`, with `x_m ∈ {-1,1}^(2m+1)`.
  The sequence starts at `n = 1`, which does not affect the limits. Case (c) is stated
  separately although it is case (a) with `c = 0`.

## Files

| File | Content |
|---|---|
| `Paper/Statements.lean` | definitions and statements only |
| `Paper/*.lean` (others) | proofs |
| `Verify.lean` | the quick check above |
| `results.txt` | pairs of statement and proof read by `check.sh` |
| `approved.sha256` | hashes of the approved `Paper/Statements.lean` and `results.txt` |
| `check.sh` | the full check |
| `TRANSLATION.md`, `STATUS.md` | working notes on the translation and its review (in Japanese) |

## License

The code is licensed under the Apache License 2.0 (file `LICENSE`).
Copyright 2026 Toyotaka Sakai.
