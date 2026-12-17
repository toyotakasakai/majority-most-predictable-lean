import Paper.Theorem2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Theorem 2(b), assuming the local limit theorem — proof. -/

namespace Paper

open Finset Filter Topology

noncomputable section

lemma Rg_zero (p : ℝ) (g : ℤ → ℝ) : Rg 0 p g = g 0 := by
  simp [Rg, binomPMF]

/-- `ℙ(W_n = j)` is the convolution `conv3` with `a = b = p(1-p)`. -/
lemma Rg_ind_conv (p : ℝ) :
    ∀ (m : ℕ) (j : ℤ), Rg m p (indZ j) = conv3 (p * (1 - p)) (1 - 2 * (p * (1 - p))) (p * (1 - p)) m j := by
  intro m
  induction m with
  | zero => intro j; rw [Rg_zero]; simp [indZ, conv3, eq_comm]
  | succ m ih =>
    intro j
    rw [Rg_succ]
    have e1 : (fun i => indZ j (i + 1)) = indZ (j - 1) := by
      funext i; unfold indZ; congr 1; apply propext; omega
    have e2 : (fun i => indZ j (i - 1)) = indZ (j + 1) := by
      funext i; unfold indZ; congr 1; apply propext; omega
    rw [e1, e2, ih, ih, ih, conv3]
    ring

theorem theorem2b_given_LLT : Theorem2b_given_LLT := by
  intro hLLT p hp0 hp1
  set q := 1 - p with hq
  have hq0 : 0 < q := by rw [hq]; linarith
  have hpq : 0 < p * q := mul_pos hp0 hq0
  have hpq4 : p * q ≤ 1 / 4 := by nlinarith [sq_nonneg (p - q)]
  -- the values V(n)
  refine ⟨fun n => 1 / 2 + p / 2 * probDiff01 ((n - 1) / 2) p, ?_, ?_⟩
  · intro n hn _
    obtain ⟨m, rfl⟩ := hn
    have hm : (2 * m + 1 - 1) / 2 = m := by omega
    simp only [hm]
    exact V_majority m hp0.le hp1.le
  · have hm : ∀ m : ℕ, (2 * m + 1 - 1) / 2 = m := fun m => by omega
    simp only [hm]
    -- local limit theorem for j = 0 and j = 1
    have hL : ∀ j : ℤ, Tendsto (fun m : ℕ => Real.sqrt (2 * (p * q)) * Real.sqrt m * Rg m p (indZ j))
        atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
      intro j
      have := hLLT (p * q) (1 - 2 * (p * q)) (p * q) hpq (by linarith) hpq (by ring) (by ring) j
      simp only [Rg_ind_conv, show p * q + p * q = 2 * (p * q) by ring] at this ⊢
      exact this
    have h01 : ∀ m, probDiff01 m p = Rg m p (indZ 0) + Rg m p (indZ 1) := by
      intro m
      rw [probDiff01_eq, ← Rg_add]
      congr 1; funext j; unfold ind01 indZ; split_ifs <;> (try norm_num) <;> omega
    -- √((2m+1)/m) → √2
    have hratio : Tendsto (fun m : ℕ => Real.sqrt ((2 * m + 1) / m)) atTop (𝓝 (Real.sqrt 2)) := by
      have h1 : Tendsto (fun m : ℕ => (2 : ℝ) + 1 / m) atTop (𝓝 (2 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at h1
      have h2 := (Real.continuous_sqrt.tendsto 2).comp h1
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      simp only [Function.comp]
      congr 1
      have : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      field_simp
    set L := 1 / Real.sqrt (2 * Real.pi)
    set c := Real.sqrt (2 * (p * q))
    have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
    have hlim := ((hratio.mul ((hL 0).add (hL 1))).const_mul (p / 2 / c))
    have hval : p / 2 / c * (Real.sqrt 2 * (L + L)) = Real.sqrt (p / q) * L := by
      have hs : Real.sqrt (p / q) = p / Real.sqrt (p * q) := by
        rw [Real.sqrt_div' p hq0.le, Real.sqrt_mul hp0.le]
        have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
        have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
        field_simp
        rw [Real.sq_sqrt hp0.le]
      have hc' : c = Real.sqrt 2 * Real.sqrt (p * q) := by
        simp only [c]; rw [Real.sqrt_mul (by norm_num)]
      have h2 : 0 < Real.sqrt 2 := by positivity
      have h3 : 0 < Real.sqrt (p * q) := Real.sqrt_pos.mpr hpq
      rw [hs, hc']
      field_simp
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    rw [h01]
    have hs : Real.sqrt (2 * m + 1) = Real.sqrt ((2 * m + 1) / m) * Real.sqrt m := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; field_simp
    rw [hs]
    field_simp
    ring

end

end Paper
