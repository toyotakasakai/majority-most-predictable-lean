import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Sign.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# "Majority is most predictable", Theorem 1 — statements only

Definitions follow Section 3 of the paper. No proofs here.
-/

namespace Paper

open Finset

noncomputable section

/-- Section 3: lists of votes `x ∈ {-1,1}^n`. A vote is a `SignType` value other than `0`. -/
abbrev Votes (n : ℕ) := {x : Fin n → SignType // ∀ i, x i ≠ 0}

/-- Section 3: seen lists `y ∈ {-1,0,1}^n` (`0` means the vote is not seen). -/
abbrev Seen (n : ℕ) := Fin n → SignType

/-- Appendix A, notation: `s(x) = x_1 + ⋯ + x_n`. The margin of `x` is `|s(x)|`. -/
def sumV {n : ℕ} (x : Votes n) : ℤ := ∑ i, ((x.1 i : SignType) : ℤ)

/-- Appendix A, notation: `s(y) = y_1 + ⋯ + y_n`. -/
def sumS {n : ℕ} (y : Seen n) : ℤ := ∑ i, ((y i : SignType) : ℤ)

/-- Section 3: the list `-x`. -/
def negV {n : ℕ} (x : Votes n) : Votes n :=
  ⟨fun i => -x.1 i, fun i h => x.2 i (by
    have h' := congrArg Neg.neg h
    simpa using h')⟩

/-- Section 3: the list with the voters permuted by `σ`. -/
def permV {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Votes n) : Votes n :=
  ⟨fun i => x.1 (σ i), fun i => x.2 (σ i)⟩

/-- Section 3: a rule is a function `f : {-1,1}^n → [-1,1]`. -/
def IsRule {n : ℕ} (f : Votes n → ℝ) : Prop := ∀ x, -1 ≤ f x ∧ f x ≤ 1

/-- Section 3: `f` is anonymous if `f(x)` depends only on `x_1 + ⋯ + x_n`. -/
def Anonymous {n : ℕ} (f : Votes n → ℝ) : Prop := ∀ x x' : Votes n, sumV x = sumV x' → f x = f x'

/-- Section 3: `f` is neutral if `f(-x) = -f(x)` for all `x`. -/
def Neutral {n : ℕ} (f : Votes n → ℝ) : Prop := ∀ x : Votes n, f (negV x) = -f x

/-- Section 3: majority rule `M_n`: `1` if `x_1 + ⋯ + x_n > 0`, `-1` otherwise. -/
def majority (n : ℕ) (x : Votes n) : ℝ := if 0 < sumV x then 1 else -1

/-- Section 3: probability that voter `i` is seen as `b` when the vote is `a`:
the vote is seen (`b = a`) with probability `p`, and not seen (`b = 0`) with probability `1 - p`. -/
def seeProb (p : ℝ) (a b : SignType) : ℝ := if b = a then p else if b = 0 then 1 - p else 0

/-- Section 3 / Appendix A: `P(y | x) = ℙ(Y = y | X = x)`. Each vote is seen independently
of the votes and of the other votes, so the probability is the product over voters. -/
def condProb {n : ℕ} (p : ℝ) (y : Seen n) (x : Votes n) : ℝ := ∏ i, seeProb p (x.1 i) (y i)

/-- Section 3: a forecast is a function `d : {-1,0,1}^n → [-1,1]`. -/
def IsForecast {n : ℕ} (d : Seen n → ℝ) : Prop := ∀ y, -1 ≤ d y ∧ d y ≤ 1

/-- Section 3, (1): accuracy `½(1 + f(x) 𝔼_p[d(Y) | X = x])`. -/
def accuracy {n : ℕ} (p : ℝ) (f : Votes n → ℝ) (d : Seen n → ℝ) (x : Votes n) : ℝ :=
  (1 + f x * ∑ y, d y * condProb p y x) / 2

/-- Section 3: `μ` is a distribution of the votes on `{-1,1}^n`. -/
def IsDistribution {n : ℕ} (μ : Votes n → ℝ) : Prop := (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

/-- Section 3: `μ` is symmetric if it is invariant under every permutation of the voters
and under replacing `x` by `-x`. -/
def Symmetric {n : ℕ} (μ : Votes n → ℝ) : Prop :=
  (∀ (σ : Equiv.Perm (Fin n)) (x : Votes n), μ (permV σ x) = μ x) ∧ ∀ x, μ (negV x) = μ x

/-- Section 3: `½(1 + 𝔼_{p,μ}[f(X) d(Y)])`. -/
def expectedAccuracy {n : ℕ} (p : ℝ) (f : Votes n → ℝ) (μ : Votes n → ℝ) (d : Seen n → ℝ) : ℝ :=
  (1 + ∑ x, ∑ y, μ x * f x * d y * condProb p y x) / 2

/-- The values `½(1 + 𝔼_{p,μ}[f(X) d(Y)])` over all forecasts `d`.
`V_p(f, μ)` is the greatest element of this set. -/
def predSet {n : ℕ} (p : ℝ) (f : Votes n → ℝ) (μ : Votes n → ℝ) : Set ℝ :=
  {v | ∃ d, IsForecast d ∧ v = expectedAccuracy p f μ d}

/-- The values `min_x ½(1 + f(x) 𝔼_p[d(Y) | X = x])` over all forecasts `d`
(the minimum over `x` is required to exist). `V_p(f)` is the greatest element of this set. -/
def guarSet {n : ℕ} (p : ℝ) (f : Votes n → ℝ) : Set ℝ :=
  {v | ∃ d, IsForecast d ∧ IsLeast (Set.range (accuracy p f d)) v}

/-- Section 4: the sample majority forecast `d*`: `1`, `0` or `-1` if `y_1 + ⋯ + y_n`
is positive, zero or negative. -/
def sampleMajority {n : ℕ} (y : Seen n) : ℝ :=
  if 0 < sumS y then 1 else if sumS y = 0 then 0 else -1

/-- Theorem 1(a). For odd `n ≥ 3`, `0 < p < 1`, an anonymous and neutral rule `f` and a symmetric
distribution `μ`: `V_p(f, μ)` and `V_p(M_n, μ)` exist (as maxima), `V_p(f, μ) ≤ V_p(M_n, μ)`, and
equality holds iff `f` agrees with `M_n` or with `-M_n` at all lists with positive probability. -/
def Theorem1a : Prop :=
  ∀ (n : ℕ), Odd n → 3 ≤ n → ∀ (p : ℝ), 0 < p → p < 1 →
  ∀ (f : Votes n → ℝ), IsRule f → Anonymous f → Neutral f →
  ∀ (μ : Votes n → ℝ), IsDistribution μ → Symmetric μ →
  ∃ v w : ℝ, IsGreatest (predSet p f μ) v ∧ IsGreatest (predSet p (majority n) μ) w ∧ v ≤ w ∧
    (v = w ↔ ((∀ x, 0 < μ x → f x = majority n x) ∨ (∀ x, 0 < μ x → f x = -majority n x)))

/-- Theorem 1(b). For odd `n ≥ 3`, `0 < p < 1` and an anonymous and neutral rule `f`:
`V_p(f)` and `V_p(M_n)` exist (as max-min values) and `V_p(f) ≤ V_p(M_n)`. -/
def Theorem1b : Prop :=
  ∀ (n : ℕ), Odd n → 3 ≤ n → ∀ (p : ℝ), 0 < p → p < 1 →
  ∀ (f : Votes n → ℝ), IsRule f → Anonymous f → Neutral f →
  ∃ v w : ℝ, IsGreatest (guarSet p f) v ∧ IsGreatest (guarSet p (majority n)) w ∧ v ≤ w

/-- Theorem 1, last sentence. For `f = M_n`, the maximum in `V_p(M_n, μ)` (every symmetric `μ`)
and in `V_p(M_n)` is attained by the sample majority forecast `d*`. -/
def Theorem1_dstar : Prop :=
  ∀ (n : ℕ), Odd n → 3 ≤ n → ∀ (p : ℝ), 0 < p → p < 1 →
  IsForecast (sampleMajority (n := n)) ∧
  (∀ (μ : Votes n → ℝ), IsDistribution μ → Symmetric μ →
    IsGreatest (predSet p (majority n) μ) (expectedAccuracy p (majority n) μ sampleMajority)) ∧
  ∃ w : ℝ, IsGreatest (guarSet p (majority n)) w ∧
    IsLeast (Set.range (accuracy p (majority n) sampleMajority)) w


/-- Theorem 2: `ℙ(B = k)` for `B` binomially distributed with `m` trials and success
probability `p` (used for `0 ≤ k ≤ m`). -/
def binomPMF (m : ℕ) (p : ℝ) (k : ℕ) : ℝ := (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)

/-- Theorem 2: `ℙ(B - B' ∈ {0, 1})` for independent `B`, `B'`, each binomial with `m` trials and
success probability `p`. -/
def probDiff01 (m : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ range (m + 1), ∑ l ∈ range (m + 1),
    if (k : ℤ) - l = 0 ∨ (k : ℤ) - l = 1 then binomPMF m p k * binomPMF m p l else 0

/-- Theorem 2(a). For `0 < p < 1` and odd `n ≥ 3`, with `B_n, B_n'` binomial with `(n-1)/2` trials:
`V_p(M_n) = ½ + (p/2) ℙ(B_n - B_n' ∈ {0,1})` (as a max-min value that exists), and
`V_p(M_{n+2}) < V_p(M_n)`. -/
def Theorem2a : Prop :=
  ∀ (p : ℝ), 0 < p → p < 1 → ∀ (n : ℕ), Odd n → 3 ≤ n →
  IsGreatest (guarSet p (majority n)) (1 / 2 + p / 2 * probDiff01 ((n - 1) / 2) p) ∧
  ∃ w : ℝ, IsGreatest (guarSet p (majority (n + 2))) w ∧
    w < 1 / 2 + p / 2 * probDiff01 ((n - 1) / 2) p

/-- Theorem 2(b). For `0 < p < 1`, writing `V(n)` for `V_p(M_n)` (which exists for odd `n ≥ 3`),
`√n (V_p(M_n) - ½) → √(p/(1-p)) · 1/√(2π)` as `n → ∞` through the odd numbers `n = 2m+1`. -/
def Theorem2b : Prop :=
  ∀ (p : ℝ), 0 < p → p < 1 →
  ∃ V : ℕ → ℝ, (∀ n : ℕ, Odd n → 3 ≤ n → IsGreatest (guarSet p (majority n)) (V n)) ∧
    Filter.Tendsto (fun m : ℕ => Real.sqrt (2 * m + 1) * (V (2 * m + 1) - 1 / 2)) Filter.atTop
      (nhds (Real.sqrt (p / (1 - p)) * (1 / Real.sqrt (2 * Real.pi))))

/-- `ℙ(S_m = j)` for `S_m` the sum of `m` independent variables, each `-1`, `0`, `1` with
probabilities `a`, `c`, `b` (the `m`-fold convolution). -/
def conv3 (a c b : ℝ) : ℕ → ℤ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | m + 1, j => a * conv3 a c b m (j + 1) + c * conv3 a c b m j + b * conv3 a c b m (j - 1)

/-- Premise (not proved here): the local limit theorem for lattice variables
(Durrett, *Probability: Theory and Examples*, 5th ed., Thm. 3.5.3; Gnedenko 1948, as stated in
Szewczak–Weber, arXiv:2208.02700, Thm. 1.4), in the special
case of variables with values `-1, 0, 1`, all with positive probability, and mean `0`
(so the maximal span is `1` and the variance is `σ² = a + b`):
`σ √m ℙ(S_m = j) → 1/√(2π)` for every integer `j`. -/
def LocalLimitTheorem : Prop :=
  ∀ (a c b : ℝ), 0 < a → 0 < c → 0 < b → a + c + b = 1 → b - a = 0 → ∀ j : ℤ,
    Filter.Tendsto (fun m : ℕ => Real.sqrt (a + b) * Real.sqrt m * conv3 a c b m j) Filter.atTop
      (nhds (1 / Real.sqrt (2 * Real.pi)))

/-- Theorem 2(b), assuming the local limit theorem (as the paper's proof does). -/
def Theorem2b_given_LLT : Prop := LocalLimitTheorem → Theorem2b

/-- Proposition 1: dictatorship of voter `i`, `f(x) = x_i`. -/
def dictator {n : ℕ} (i : Fin n) (x : Votes n) : ℝ := ((x.1 i : SignType) : ℝ)

/-- Proposition 1. For odd `n ≥ 3` and `0 < p < 1`: for every neutral rule `f` (anonymous or not),
`V_p(f)` exists and `V_p(f) ≤ (1+p)/2`; and if one fixed voter `i` decides, `V_p(f) = (1+p)/2`. -/
def Proposition1 : Prop :=
  ∀ (n : ℕ), Odd n → 3 ≤ n → ∀ (p : ℝ), 0 < p → p < 1 →
  (∀ (f : Votes n → ℝ), IsRule f → Neutral f →
    ∃ v : ℝ, IsGreatest (guarSet p f) v ∧ v ≤ (1 + p) / 2) ∧
  ∀ i : Fin n, IsGreatest (guarSet p (dictator i)) ((1 + p) / 2)


/-- Proposition 2: majority of three numbers, `M_3`. -/
def maj3 (a b c : ℝ) : ℝ := if 0 < a + b + c then 1 else -1

/-- Proposition 2: representative democracy for `n = 9`. Voters `1,2,3`, `4,5,6`, `7,8,9` of the
paper are `0,1,2`, `3,4,5`, `6,7,8` here. `f(x) = M_3(M_3(x_1,x_2,x_3), M_3(x_4,x_5,x_6), M_3(x_7,x_8,x_9))`. -/
def repDemocracy (x : Votes 9) : ℝ :=
  let v : Fin 9 → ℝ := fun i => ((x.1 i : SignType) : ℝ)
  maj3 (maj3 (v 0) (v 1) (v 2)) (maj3 (v 3) (v 4) (v 5)) (maj3 (v 6) (v 7) (v 8))

/-- Proposition 2. (a) `p = 0.9`: `V_{0.9}(f) = 67897327/80000000 ≈ 0.849`,
`V_{0.9}(M_9) = 825592343/1000000000 ≈ 0.826`, so `f` is more predictable.
(b) `p = 0.5`: `V_{0.5}(f) ≤ 317/512` and `V_{0.5}(M_9) = 319/512`. -/
def Proposition2 : Prop :=
  (IsGreatest (guarSet (9/10) repDemocracy) (67897327 / 80000000) ∧
    IsGreatest (guarSet (9/10) (majority 9)) (825592343 / 1000000000) ∧
    (825592343 / 1000000000 : ℝ) < 67897327 / 80000000) ∧
  ((∃ v : ℝ, IsGreatest (guarSet (1/2) repDemocracy) v ∧ v ≤ 317 / 512) ∧
    IsGreatest (guarSet (1/2) (majority 9)) (319 / 512))


/-- Proposition 3: the standard normal distribution function `Φ`. -/
def Phi (z : ℝ) : ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z

/-- Proposition 3(a). There is a constant `C` such that for all odd `n ≥ 3`, all `0 < p < 1` and
all `x` with margin `t = |x_1 + ⋯ + x_n|`, the accuracy of `d*` under `M_n` at `x` differs from
`Φ(t/√n · √(p/(1-p)))` by at most `C / √(n p (1-p))`. -/
def Proposition3a : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ), Odd n → 3 ≤ n → ∀ (p : ℝ), 0 < p → p < 1 → ∀ x : Votes n,
    |accuracy p (majority n) sampleMajority x
        - Phi (|(sumV x : ℝ)| / Real.sqrt n * Real.sqrt (p / (1 - p)))|
      ≤ C / Real.sqrt (n * p * (1 - p))

/-- Section 3: `μ_n`, independent and fair votes (uniform on `{-1,1}^n`). -/
def fairVotes (n : ℕ) (_x : Votes n) : ℝ := 1 / 2 ^ n

/-- Proposition 3(b). For `0 < p < 1`, writing `V(n)` for `V_p(M_n, μ_n)` (which exists for odd
`n ≥ 3`), `V(n) → ½ + arcsin(√p)/π` as `n → ∞` through the odd numbers `n = 2m+1`. -/
def Proposition3b : Prop :=
  ∀ (p : ℝ), 0 < p → p < 1 → ∃ V : ℕ → ℝ,
    (∀ n : ℕ, Odd n → 3 ≤ n → IsGreatest (predSet p (majority n) (fairVotes n)) (V n)) ∧
    Filter.Tendsto (fun m : ℕ => V (2 * m + 1)) Filter.atTop
      (nhds (1 / 2 + Real.arcsin (Real.sqrt p) / Real.pi))

/-- `ℙ(B - B' ≤ z)` for independent binomial `B` (`a` trials) and `B'` (`b` trials), success
probability `p`. -/
def probDiffLe (a b : ℕ) (p z : ℝ) : ℝ :=
  ∑ k ∈ range (a + 1), ∑ l ∈ range (b + 1),
    if (k : ℝ) - l ≤ z then binomPMF a p k * binomPMF b p l else 0

/-- Known theorem used as a premise: the Berry–Esseen inequality for sums of independent,
not necessarily identically distributed variables, applied to `a` variables `R_i` and `b`
variables `-R_i`, `R_i` Bernoulli(`p`). Here `σ² = (a+b)p(1-p)` and
`Σ E|R_i - p|³ = (a+b)p(1-p)((1-p)² + p²)`. -/
def BerryEsseen : Prop :=
  ∃ C : ℝ, ∀ (a b : ℕ) (p : ℝ), 0 < p → p < 1 → 0 < a + b → ∀ z : ℝ,
    |probDiffLe a b p z
        - Phi ((z - ((a : ℝ) - b) * p) / Real.sqrt ((a + b) * p * (1 - p)))|
      ≤ C * ((a + b) * p * (1 - p) * ((1 - p) ^ 2 + p ^ 2))
          / Real.sqrt ((a + b) * p * (1 - p)) ^ 3

/-- Proposition 3, assuming the Berry–Esseen inequality (as the paper's proof does). -/
def Proposition3_given_BE : Prop := BerryEsseen → Proposition3a ∧ Proposition3b

/-- Corollary to Proposition 3(a). Fix `0 < p < 1`. For each odd `n = 2m+1` take a list `x_n`
of `n` votes, and write `r_n = |x_1 + ⋯ + x_n| / √n` for its margin divided by `√n` and `A_n` for
the accuracy of `d*` under `M_n` at `x_n`. As `n → ∞`:
(i) if `r_n → c`, then `A_n → Φ(c √(p/(1-p)))`;
(ii) if `r_n → ∞`, then `A_n → 1`;
(iii) if `r_n → 0`, then `A_n → ½`. -/
def Corollary3 : Prop :=
  ∀ (p : ℝ), 0 < p → p < 1 → ∀ x : (m : ℕ) → Votes (2 * m + 1),
    let r : ℕ → ℝ := fun m => |(sumV (x m) : ℝ)| / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)
    let A : ℕ → ℝ := fun m => accuracy p (majority (2 * m + 1)) sampleMajority (x m)
    (∀ c : ℝ, Filter.Tendsto r Filter.atTop (nhds c) →
        Filter.Tendsto A Filter.atTop (nhds (Phi (c * Real.sqrt (p / (1 - p)))))) ∧
    (Filter.Tendsto r Filter.atTop Filter.atTop → Filter.Tendsto A Filter.atTop (nhds 1)) ∧
    (Filter.Tendsto r Filter.atTop (nhds 0) → Filter.Tendsto A Filter.atTop (nhds (1 / 2)))

/-- Corollary to Proposition 3(a), assuming the Berry–Esseen inequality. -/
def Corollary3_given_BE : Prop := BerryEsseen → Corollary3

end

end Paper
