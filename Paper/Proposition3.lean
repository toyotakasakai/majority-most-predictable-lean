import Paper.Statements
import Paper.Proofs
import Paper.Theorem2
import Paper.Prop3Gauss
import Mathlib.Probability.CentralLimitTheorem

/-! # Proposition 3, assuming the Berry–Esseen inequality. Part (a). -/

namespace Paper

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

noncomputable section

variable {n : ℕ}

/-! ## Sums over seen lists for a canonical vote list. -/

lemma Tl_const (p : ℝ) (c : ℝ) : ∀ l : List SignType, Tl p l (fun _ => c) = c
  | [] => rfl
  | a :: l => by simp only [Tl, Tl_const p c l]; ring

lemma Tl_two (p : ℝ) (a b : ℕ) (g : ℤ → ℝ) :
    Tl p (List.replicate a 1 ++ List.replicate b (-1)) g
      = ∑ k ∈ range (a + 1), ∑ l ∈ range (b + 1),
          binomPMF a p k * binomPMF b p l * g ((k : ℤ) - l) := by
  rw [Tl_replicate_append]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hb : List.replicate b (-1 : SignType) = List.replicate b (-1) ++ [] := by simp
  rw [hb, Tl_replicate_append, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp only [Tl]
  have : (0 : ℤ) + ((-1 : SignType) : ℤ) * l + ((1 : SignType) : ℤ) * k = (k : ℤ) - l := by
    simp; ring
  rw [this]; ring

/-- The vote list whose first `a` votes are `1` and the rest `-1`. -/
def xcan (n a : ℕ) : Votes n :=
  ⟨fun i => if i.val < a then 1 else -1, fun i => by dsimp only; split_ifs <;> decide⟩

lemma ofFn_xcan (n a : ℕ) (ha : a ≤ n) :
    List.ofFn (xcan n a).1 = List.replicate a 1 ++ List.replicate (n - a) (-1) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn, xcan, List.getElem_append, List.length_replicate,
      List.getElem_replicate]
    split_ifs <;> first | rfl | omega

lemma pos_xcan (n a : ℕ) (ha : a ≤ n) : pos (xcan n a) = a := by
  unfold pos
  have : Finset.univ.filter (fun i : Fin n => (xcan n a).1 i = 1)
      = Finset.univ.filter (fun i : Fin n => i.val < a) := by
    ext i; simp [xcan]
  rw [this, Fin.card_filter_val_lt]
  omega

lemma pos_le (x : Votes n) : pos x ≤ n := by
  unfold pos
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `M_n(x) E_p[d*(Y) | X = x] = Σ_{k,l} B_a(k) B_b(l) sgn(k - l)`, with `a` the number of votes for
the winner and `b = n - a`. -/
lemma majEd_eq (hn : Odd n) (p : ℝ) (x : Votes n) :
    ∃ a : ℕ, a ≤ n ∧ ((a : ℤ) - (n - a : ℕ) = |sumV x|) ∧
      majority n x * Ed p x = Tl p (List.replicate a 1 ++ List.replicate (n - a) (-1)) sgnZ := by
  -- reduce to a list with positive sum
  obtain ⟨z, hzpos, hz⟩ : ∃ z : Votes n, 0 < sumV z ∧ |sumV z| = |sumV x| ∧
      majority n z * Ed p z = majority n x * Ed p x := by
    by_cases hs : 0 < sumV x
    · exact ⟨x, hs, rfl, rfl⟩
    · have h0 := sumV_odd hn x
      refine ⟨negV x, by rw [sumV_negV]; omega, by rw [sumV_negV, abs_neg], ?_⟩
      rw [majority_neutral hn x, Ed_negV]; ring
  obtain ⟨habs, hprod⟩ := hz
  refine ⟨pos z, pos_le z, ?_, ?_⟩
  · have := sumV_eq_pos z
    rw [← habs, abs_of_pos hzpos]
    have hle := pos_le z
    push_cast [hle]
    omega
  · rw [← hprod]
    have hm : majority n z = 1 := by unfold majority; rw [if_pos hzpos]
    have hsum : sumV z = sumV (xcan n (pos z)) := by
      have h1 := sumV_eq_pos z
      have h2 := sumV_eq_pos (xcan n (pos z))
      rw [pos_xcan n _ (pos_le z)] at h2
      omega
    obtain ⟨σ, hσ⟩ := exists_perm_of_sumV_eq z (xcan n (pos z)) hsum
    have hE : Ed p z = Ed p (xcan n (pos z)) := by rw [hσ, Ed_permV]
    rw [hm, one_mul, hE]
    have h1 : Ed p (xcan n (pos z)) = ∑ y : Seen n, sgnZ (sumS y) * condProb p y (xcan n (pos z)) := rfl
    rw [h1, sum_seen_eq_Tl, ofFn_xcan n _ (pos_le z)]


/-! ## The normal distribution function. -/

lemma Phi_eq (z : ℝ) : Phi z = (gaussianReal 0 1).real (Set.Iic z) := by
  unfold Phi; exact cdf_eq_real _ z

lemma gaussian_singleton (a : ℝ) : (gaussianReal 0 1) {a} = 0 := by
  haveI := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact measure_singleton a

lemma Phi_neg (u : ℝ) : Phi (-u) = 1 - Phi u := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  rw [Phi_eq, Phi_eq, ← hmap, map_measureReal_apply (by fun_prop) measurableSet_Iic, hmap]
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iic (-u) = Set.Ici u := by
    ext x; simp
  rw [hpre]
  have hae : Set.Ioi u =ᵐ[gaussianReal 0 1] Set.Ici u := Ioi_ae_eq_Ici' (gaussian_singleton u)
  rw [← measureReal_congr hae, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]

lemma Phi_tendsto_left (a : ℝ) : Tendsto Phi (𝓝[<] a) (𝓝 (Phi a)) := by
  have hmono : Monotone Phi := fun x y h => by unfold Phi; exact monotone_cdf _ h
  have hl : Function.leftLim Phi a = Phi a := by
    have h1 : (cdf (gaussianReal 0 1)).measure {a} = 0 := by
      rw [measure_cdf]; exact gaussian_singleton a
    rw [StieltjesFunction.measure_singleton] at h1
    have h2 : Function.leftLim Phi a ≤ Phi a := hmono.leftLim_le le_rfl
    have h3 : Phi a - Function.leftLim Phi a ≤ 0 := by
      have := ENNReal.ofReal_eq_zero.mp h1
      exact this
    linarith
  rw [← hl]
  exact hmono.tendsto_leftLim a


/-! ## Part (a). -/

/-- The double sum `T(g) = Σ_{k,l} B_a(k) B_b(l) g(k - l) = 𝔼 g(K - L)`. -/
def Tsum (a b : ℕ) (p : ℝ) (g : ℤ → ℝ) : ℝ :=
  ∑ k ∈ range (a + 1), ∑ l ∈ range (b + 1), binomPMF a p k * binomPMF b p l * g ((k : ℤ) - l)

lemma Tsum_one (a b : ℕ) (p : ℝ) : Tsum a b p (fun _ => 1) = 1 := by
  have h := Tl_two p a b (fun _ => 1)
  rw [Tl_const] at h
  unfold Tsum
  exact h.symm

lemma probDiffLe_eq (a b : ℕ) (p z : ℝ) :
    probDiffLe a b p z = Tsum a b p (fun j => if (j : ℝ) ≤ z then 1 else 0) := by
  unfold probDiffLe Tsum
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  push_cast
  split_ifs <;> ring

lemma probDiffLe_lt (a b : ℕ) (p w : ℝ) (hw0 : 0 < w) (hw1 : w < 1) :
    probDiffLe a b p (-w) = Tsum a b p (fun j => if j < 0 then 1 else 0) := by
  rw [probDiffLe_eq]
  unfold Tsum
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  congr 1
  have : ((((k : ℤ) - l : ℤ)) : ℝ) ≤ -w ↔ (k : ℤ) - l < 0 := by
    constructor
    · intro h
      by_contra h'
      push_neg at h'
      have : (0 : ℝ) ≤ (((k : ℤ) - l : ℤ) : ℝ) := by exact_mod_cast h'
      linarith
    · intro h
      have : ((k : ℤ) - l : ℤ) ≤ -1 := by omega
      have : (((k : ℤ) - l : ℤ) : ℝ) ≤ -1 := by exact_mod_cast this
      linarith
  simp only [this]

lemma Tsum_sgn (a b : ℕ) (p : ℝ) :
    Tsum a b p sgnZ = Tsum a b p (fun _ => 1) - Tsum a b p (fun j => if (j : ℝ) ≤ 0 then 1 else 0)
      - Tsum a b p (fun j => if j < 0 then 1 else 0) := by
  unfold Tsum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  have h : ∀ j : ℤ, sgnZ j = 1 - (if (j : ℝ) ≤ 0 then 1 else 0) - (if j < 0 then 1 else 0) := by
    intro j
    unfold sgnZ
    have e : ((j : ℝ) ≤ 0) ↔ j ≤ 0 := by constructor <;> intro h <;> exact_mod_cast h
    by_cases h1 : 0 < j
    · rw [if_pos h1, if_neg (by rw [e]; omega), if_neg (by omega)]; ring
    · by_cases h2 : j = 0
      · subst h2; simp
      · rw [if_neg h1, if_neg h2, if_pos (by rw [e]; omega), if_pos (by omega)]; ring
  rw [h]; ring

lemma sqrt_ratio {s p : ℝ} {n : ℝ} (hn : 0 < n) (hp0 : 0 < p) (hp1 : p < 1) :
    s * p / Real.sqrt (n * p * (1 - p)) = s / Real.sqrt n * Real.sqrt (p / (1 - p)) := by
  have h1 : 0 < 1 - p := by linarith
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hn.le, Real.sqrt_div hp0.le]
  have hsp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
  have : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr h1
  have : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  field_simp
  rw [Real.sq_sqrt hp0.le]

theorem prop3a_of_BE (hBE : BerryEsseen) : Proposition3a := by
  obtain ⟨C, hC⟩ := hBE
  refine ⟨max C 0, fun n hn hn3 p hp0 hp1 x => ?_⟩
  obtain ⟨a, ha, hab, hT⟩ := majEd_eq hn p x
  set b := n - a with hb
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hab' : (a : ℝ) + b = n := by
    have : a + b = n := by omega
    exact_mod_cast this
  have hdiff : (a : ℝ) - b = |(sumV x : ℝ)| := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hab
    push_cast at this
    rw [this]
  set σ := Real.sqrt (n * p * (1 - p)) with hσ
  have hv : 0 < (n : ℝ) * p * (1 - p) := by
    have : 0 < 1 - p := by linarith
    positivity
  have hσpos : 0 < σ := Real.sqrt_pos.mpr hv
  have hσsq : σ ^ 2 = n * p * (1 - p) := Real.sq_sqrt hv.le
  set u := ((a : ℝ) - b) * p / σ with hu
  have hpos : 0 < a + b := by omega
  -- the bound B
  set B := C * ((a + b) * p * (1 - p) * ((1 - p) ^ 2 + p ^ 2))
      / Real.sqrt ((a + b) * p * (1 - p)) ^ 3 with hB
  have hBE0 := hC a b p hp0 hp1 hpos 0
  have hσ' : Real.sqrt (((a : ℝ) + b) * p * (1 - p)) = σ := by rw [hab']
  rw [hσ'] at hBE0
  -- accuracy
  have hacc : accuracy p (majority n) sampleMajority x
      = 1 - (Tsum a b p (fun j => if (j : ℝ) ≤ 0 then 1 else 0)
          + Tsum a b p (fun j => if j < 0 then 1 else 0)) / 2 := by
    have : accuracy p (majority n) sampleMajority x = (1 + majority n x * Ed p x) / 2 := rfl
    rw [this, hT, Tl_two]
    have h2 := Tsum_sgn a b p
    unfold Tsum at h2 ⊢
    rw [h2]
    have h1 := Tsum_one a b p
    unfold Tsum at h1
    rw [h1]; ring
  set Ile := Tsum a b p (fun j => if (j : ℝ) ≤ 0 then 1 else 0)
  set Ilt := Tsum a b p (fun j => if j < 0 then 1 else 0)
  have hQ : 0 ≤ ((a + b : ℝ) * p * (1 - p) * ((1 - p) ^ 2 + p ^ 2)) / σ ^ 3 := by
    have : 0 < 1 - p := by linarith
    positivity
  have hQle : ((a + b : ℝ) * p * (1 - p) * ((1 - p) ^ 2 + p ^ 2)) / σ ^ 3 ≤ 1 / σ := by
    rw [hab', ← hσsq, div_le_div_iff₀ (by positivity) hσpos]
    have : (1 - p) ^ 2 + p ^ 2 ≤ 1 := by nlinarith
    have : 0 ≤ σ ^ 2 := by positivity
    calc σ ^ 2 * ((1 - p) ^ 2 + p ^ 2) * σ ≤ σ ^ 2 * 1 * σ := by gcongr
      _ = 1 * σ ^ 3 := by ring
  -- B ≤ max C 0 / σ
  have hBle : ∀ t : ℝ, |t| ≤ C * ((a + b : ℝ) * p * (1 - p) * ((1 - p) ^ 2 + p ^ 2)) / σ ^ 3 →
      |t| ≤ max C 0 / σ := by
    intro t ht
    have : C * ((a + b : ℝ) * p * (1 - p) * ((1 - p) ^ 2 + p ^ 2)) / σ ^ 3
        ≤ max C 0 * (1 / σ) := by
      rw [mul_div_assoc]
      calc C * (((a + b : ℝ) * p * (1 - p) * ((1 - p) ^ 2 + p ^ 2)) / σ ^ 3)
          ≤ max C 0 * (((a + b : ℝ) * p * (1 - p) * ((1 - p) ^ 2 + p ^ 2)) / σ ^ 3) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hQ
        _ ≤ max C 0 * (1 / σ) := mul_le_mul_of_nonneg_left hQle (le_max_right _ _)
    rw [mul_one_div] at this
    linarith
  -- the bound at z = 0
  have hle : |Ile - Phi (-u)| ≤ max C 0 / σ := by
    apply hBle
    have e : (0 - ((a : ℝ) - b) * p) / σ = -u := by rw [hu]; ring
    have hI : Ile = probDiffLe a b p 0 := (probDiffLe_eq a b p 0).symm
    rw [← e, hI]
    exact hBE0
  -- the bound for `<`, by a limit from the left
  have hlt : |Ilt - Phi (-u)| ≤ max C 0 / σ := by
    have hev : ∀ᶠ w in 𝓝[>] (0 : ℝ), |Ilt - Phi ((-w - ((a : ℝ) - b) * p) / σ)| ≤ max C 0 / σ := by
      have : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
      filter_upwards [this] with w hw
      apply hBle
      have h := hC a b p hp0 hp1 hpos (-w)
      rw [hσ', probDiffLe_lt a b p w hw.1 hw.2] at h
      exact h
    have hlim : Tendsto (fun w : ℝ => (-w - ((a : ℝ) - b) * p) / σ) (𝓝[>] 0) (𝓝[<] (-u)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Continuous (fun w : ℝ => (-w - ((a : ℝ) - b) * p) / σ) := by fun_prop
        have h0 := this.tendsto 0
        have e : (-(0 : ℝ) - ((a : ℝ) - b) * p) / σ = -u := by rw [hu]; ring
        rw [e] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        show (-w - ((a : ℝ) - b) * p) / σ < -u
        rw [hu, div_lt_iff₀ hσpos]
        have : (0 : ℝ) < w := hw
        field_simp
        linarith
    have ht := ((Phi_tendsto_left (-u)).comp hlim)
    have ht2 : Tendsto (fun w : ℝ => |Ilt - Phi ((-w - ((a : ℝ) - b) * p) / σ)|) (𝓝[>] 0)
        (𝓝 |Ilt - Phi (-u)|) :=
      ((tendsto_const_nhds.sub ht).abs)
    exact le_of_tendsto ht2 hev
  -- conclude
  have hu' : u = |(sumV x : ℝ)| / Real.sqrt n * Real.sqrt (p / (1 - p)) := by
    rw [hu, hdiff, hσ]; exact sqrt_ratio hnR hp0 hp1
  rw [hacc, ← hu']
  have hneg := Phi_neg u
  have : 1 - (Ile + Ilt) / 2 - Phi u = -((Ile - Phi (-u)) + (Ilt - Phi (-u))) / 2 := by
    rw [hneg]; ring
  rw [this, abs_div, abs_neg, abs_two]
  have := abs_add_le (Ile - Phi (-u)) (Ilt - Phi (-u))
  linarith


/-! ## Part (b): the central limit theorem for independent fair votes. -/

lemma card_votes (n : ℕ) : Fintype.card (Votes n) = 2 ^ n := by
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (β := fun _ : Fin n => SignType)
    (p := fun _ s => s ≠ 0)), Fintype.card_pi]
  have : Fintype.card {s : SignType // s ≠ 0} = 2 := by decide
  simp [this]

lemma sum_votes_prod {M : Type*} [CommSemiring M] (h : SignType → M) :
    ∑ x : Votes n, ∏ i, h (x.1 i) = (h (-1) + h 1) ^ n := by
  let e := Equiv.subtypePiEquivPi (β := fun _ : Fin n => SignType) (p := fun _ s => s ≠ 0)
  rw [← Fintype.sum_equiv e.symm (fun g => ∏ i, h (g i).1) _ (fun g => rfl)]
  rw [← Fintype.prod_sum (fun _ (b : {s : SignType // s ≠ 0}) => h b.1)]
  have hu : (Finset.univ : Finset {s : SignType // s ≠ 0}) = {⟨-1, by decide⟩, ⟨1, by decide⟩} := by
    decide
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hu, Finset.sum_pair (by decide)]

/-- The law of `s(X)/√n` when the votes are independent and fair. -/
def nuM (n : ℕ) : Measure ℝ :=
  Measure.sum (fun x : Votes n => ((2 : ℝ≥0∞) ^ n)⁻¹ • Measure.dirac ((sumV x : ℝ) / Real.sqrt n))

lemma integral_nuM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E) :
    ∫ z, f z ∂(nuM n) = ∑ x : Votes n, ((2 : ℝ) ^ n)⁻¹ • f ((sumV x : ℝ) / Real.sqrt n) := by
  unfold nuM
  rw [integral_sum_dirac (fun _ => by simp), tsum_fintype]
  simp [ENNReal.toReal_inv]

instance (n : ℕ) : IsProbabilityMeasure (nuM n) := by
  constructor
  unfold nuM
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, card_votes, nsmul_eq_mul]
  push_cast
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- A fair sign as a measure on `ℝ`. -/
def mu0 : Measure ℝ := Measure.sum (fun b : Bool => (2 : ℝ≥0∞)⁻¹ • Measure.dirac (if b then 1 else -1))

lemma integral_mu0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E) : ∫ z, f z ∂mu0 = (2 : ℝ)⁻¹ • (f 1 + f (-1)) := by
  unfold mu0
  rw [integral_sum_dirac (fun _ => by simp), tsum_fintype]
  simp [ENNReal.toReal_inv, smul_add]

instance : IsProbabilityMeasure mu0 := by
  constructor
  unfold mu0
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

lemma charFun_nuM (t : ℝ) :
    charFun (nuM n) t = (charFun mu0 ((Real.sqrt n)⁻¹ * t)) ^ n := by
  rw [charFun_apply_real, charFun_apply_real, integral_nuM, integral_mu0]
  have h : ∀ x : Votes n, Complex.exp (t * ((sumV x : ℝ) / Real.sqrt n : ℝ) * Complex.I)
      = ∏ i, Complex.exp (((Real.sqrt n)⁻¹ * t : ℝ) * (((x.1 i : SignType) : ℤ) : ℝ) * Complex.I) := by
    intro x
    rw [← Complex.exp_sum]
    congr 1
    unfold sumV
    push_cast
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  simp_rw [h]
  rw [← Finset.smul_sum]
  rw [sum_votes_prod (fun s : SignType =>
    Complex.exp ((((Real.sqrt n)⁻¹ * t : ℝ) : ℂ) * ((((s : ℤ) : ℝ)) : ℂ) * Complex.I))]
  rw [smul_pow, inv_pow, add_comm]
  simp

lemma mu0_mean : ∫ x, id x ∂mu0 = 0 := by rw [integral_mu0]; simp
lemma mu0_var : ∫ x, (id ^ 2 : ℝ → ℝ) x ∂mu0 = 1 := by rw [integral_mu0]; norm_num

lemma tendsto_charFun_nuM (t : ℝ) :
    Tendsto (fun n => charFun (nuM n) t) atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
  simp_rw [charFun_nuM, charFun_gaussianReal]
  have h := tendsto_charFun_inv_sqrt_mul_pow (P := mu0) (X := id) aemeasurable_id
    mu0_mean mu0_var t
  rw [Measure.map_id] at h
  convert h using 2
  push_cast; ring_nf

def nuP (n : ℕ) : ProbabilityMeasure ℝ := ⟨nuM n, inferInstance⟩
def gaussP : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩

lemma tendsto_nuP : Tendsto nuP atTop (𝓝 gaussP) :=
  ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 tendsto_charFun_nuM

lemma Phi_continuous : Continuous Phi := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · exact (continuousWithinAt_Iio_iff_Iic).1 (Phi_tendsto_left a)
  · exact (cdf (gaussianReal 0 1)).right_continuous a

lemma Phi_mem (z : ℝ) : 0 ≤ Phi z ∧ Phi z ≤ 1 := ⟨cdf_nonneg _ _, cdf_le_one _ _⟩


lemma fairVotes_eq (n : ℕ) : fairVotes n = fun _ : Votes n => 1 / (Fintype.card (Votes n) : ℝ) := by
  funext x; rw [card_votes]; unfold fairVotes; push_cast; rfl

lemma fair_dist_sym (n : ℕ) : IsDistribution (fairVotes n) ∧ Symmetric (fairVotes n) := by
  rw [fairVotes_eq]; exact uniform_dist_sym

lemma tendsto_E {c : ℝ} :
    Tendsto (fun n : ℕ => ∫ z, Phi (c * |z|) ∂(nuM n)) atTop
      (𝓝 (∫ z, Phi (c * |z|) ∂(gaussianReal 0 1))) := by
  have hc : Continuous (fun z : ℝ => Phi (c * |z|)) := Phi_continuous.comp (by fun_prop)
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound ⟨fun z => Phi (c * |z|), hc⟩ 1
    (fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have := Phi_mem (c * |x|); have := Phi_mem (c * |y|)
      rw [abs_le]; constructor <;> linarith)
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_nuP) f
  exact h

lemma arctan_eq_arcsin {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Real.arctan (Real.sqrt (p / (1 - p))) = Real.arcsin (Real.sqrt p) := by
  have hs : Real.sqrt p ∈ Set.Ioo (-(1 : ℝ)) 1 := by
    constructor
    · have := Real.sqrt_nonneg p; linarith
    · rw [Real.sqrt_lt' one_pos]; linarith
  rw [Real.arcsin_eq_arctan hs, Real.sq_sqrt hp0.le, Real.sqrt_div' _ (by linarith : 0 ≤ 1 - p)]

theorem prop3b_of_BE (hBE : BerryEsseen) : Proposition3b := by
  intro p hp0 hp1
  obtain ⟨C, hC⟩ := prop3a_of_BE hBE
  set c := Real.sqrt (p / (1 - p)) with hcdef
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  let V : ℕ → ℝ := fun n => expectedAccuracy p (majority n) (fairVotes n) sampleMajority
  refine ⟨V, fun n hn hn3 => ?_, ?_⟩
  · obtain ⟨hd, hs⟩ := fair_dist_sym n
    have := predSet_isGreatest p (majority n) (fairVotes n)
    rw [← dstar_expAcc hn hp0.le hp1.le hd hs] at this
    exact this
  · -- E n → limit
    have hlim : Tendsto (fun m : ℕ => ∫ z, Phi (c * |z|) ∂(nuM (2 * m + 1))) atTop
        (𝓝 (1 / 2 + Real.arcsin (Real.sqrt p) / Real.pi)) := by
      have h1 := (tendsto_E (c := c)).comp (show Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop by
        exact tendsto_atTop_atTop.2 (fun b => ⟨b, fun m hm => by omega⟩))
      rw [expect_Phi_abs hc0, hcdef, arctan_eq_arcsin hp0 hp1] at h1
      exact h1
    -- the difference
    have hdiff : ∀ m : ℕ, 1 ≤ m → |V (2 * m + 1) - ∫ z, Phi (c * |z|) ∂(nuM (2 * m + 1))|
        ≤ C / Real.sqrt ((2 * m + 1 : ℕ) * p * (1 - p)) := by
      intro m hm
      set n := 2 * m + 1 with hn
      have hodd : Odd n := ⟨m, rfl⟩
      have hn3 : 3 ≤ n := by omega
      obtain ⟨hd, _⟩ := fair_dist_sym n
      have hV : V n = ∑ x : Votes n, fairVotes n x * accuracy p (majority n) sampleMajority x :=
        expAcc_avg hd _
      rw [hV, integral_nuM]
      have hsum1 : ∑ _x : Votes n, ((2 : ℝ) ^ n)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, card_votes, nsmul_eq_mul]; push_cast
        field_simp
      have e : ∑ x : Votes n, fairVotes n x * accuracy p (majority n) sampleMajority x
          - ∑ x : Votes n, ((2 : ℝ) ^ n)⁻¹ • Phi (c * |(sumV x : ℝ) / Real.sqrt n|)
          = ∑ x : Votes n, ((2 : ℝ) ^ n)⁻¹ * (accuracy p (majority n) sampleMajority x
              - Phi (|(sumV x : ℝ)| / Real.sqrt n * c)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        unfold fairVotes
        rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), smul_eq_mul, mul_comm c]
        ring
      rw [e]
      calc |∑ x : Votes n, ((2 : ℝ) ^ n)⁻¹ * (accuracy p (majority n) sampleMajority x
              - Phi (|(sumV x : ℝ)| / Real.sqrt n * c))|
          ≤ ∑ x : Votes n, |((2 : ℝ) ^ n)⁻¹ * (accuracy p (majority n) sampleMajority x
              - Phi (|(sumV x : ℝ)| / Real.sqrt n * c))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : Votes n, ((2 : ℝ) ^ n)⁻¹ * (C / Real.sqrt (n * p * (1 - p))) := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            rw [abs_mul, abs_of_pos (by positivity)]
            exact mul_le_mul_of_nonneg_left (hC n hodd hn3 p hp0 hp1 x) (by positivity)
        _ = C / Real.sqrt (n * p * (1 - p)) := by rw [← Finset.sum_mul, hsum1, one_mul]
    have hzero : Tendsto (fun m : ℕ => C / Real.sqrt ((2 * m + 1 : ℕ) * p * (1 - p))) atTop (𝓝 0) := by
      have h1p : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
      have : Tendsto (fun m : ℕ => Real.sqrt ((2 * m + 1 : ℕ) * p * (1 - p))) atTop atTop := by
        refine Real.tendsto_sqrt_atTop.comp ?_
        have h2 : Tendsto (fun m : ℕ => ((2 * m + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.2 (fun b => ⟨b, fun m hm => by omega⟩))
        have := h2.atTop_mul_const h1p
        refine this.congr (fun m => ?_)
        ring
      exact this.const_div_atTop C
    have hD : Tendsto (fun m : ℕ => V (2 * m + 1) - ∫ z, Phi (c * |z|) ∂(nuM (2 * m + 1)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      rw [Real.norm_eq_abs]
      exact hdiff m hm
    have := hlim.add hD
    rw [add_zero] at this
    refine this.congr (fun m => ?_)
    ring

theorem proposition3_given_BE : Proposition3_given_BE :=
  fun hBE => ⟨prop3a_of_BE hBE, prop3b_of_BE hBE⟩

end

end Paper
