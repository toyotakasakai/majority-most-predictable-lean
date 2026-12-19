import Paper.Statements
import Paper.Proposition3

/-! # Corollary to Proposition 3(a), assuming the Berry–Esseen inequality. -/

namespace Paper

open Filter ProbabilityTheory
open scoped Topology

noncomputable section

/-- `Φ` is continuous: it is right-continuous as a distribution function and left-continuous
because the normal distribution has no atoms. -/
lemma Phi_continuousAt (a : ℝ) : ContinuousAt Phi a := by
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨continuousWithinAt_Iio_iff_Iic.mp (Phi_tendsto_left a), ?_⟩
  exact (cdf (gaussianReal 0 1)).right_continuous' a

lemma Phi_tendsto_atTop : Tendsto Phi atTop (𝓝 1) := by
  unfold Phi; exact tendsto_cdf_atTop _

/-- If `|A m - B m| ≤ e m` eventually, `e m → 0` and `B m → L`, then `A m → L`. -/
lemma tendsto_of_close {A B e : ℕ → ℝ} {L : ℝ} (hB : Tendsto B atTop (𝓝 L))
    (he : Tendsto e atTop (𝓝 0)) (hAB : ∀ᶠ m in atTop, |A m - B m| ≤ e m) :
    Tendsto A atTop (𝓝 L) := by
  have h0 : Tendsto (fun m => A m - B m) atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hAB) he
  have := h0.add hB
  simpa using this

theorem corollary3_given_BE : Corollary3_given_BE := by
  intro hBE p hp0 hp1 x
  obtain ⟨C, hC⟩ := prop3a_of_BE hBE
  intro r A
  set s := Real.sqrt (p / (1 - p)) with hs_def
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hp0 (by linarith))
  -- the error bound tends to zero
  have he : Tendsto (fun m : ℕ => C / Real.sqrt (((2 * m + 1 : ℕ) : ℝ) * p * (1 - p)))
      atTop (𝓝 0) := by
    have hq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
    have h1 : Tendsto (fun m : ℕ => ((2 * m + 1 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_natCast_atTop_atTop.comp ?_
      exact tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
    have h2 : Tendsto (fun m : ℕ => ((2 * m + 1 : ℕ) : ℝ) * p * (1 - p)) atTop atTop := by
      have := h1.atTop_mul_const hq
      simpa [mul_assoc] using this
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp h2)
  -- the bound of Proposition 3(a) along the sequence
  have hAB : ∀ᶠ m in atTop, |A m - Phi (r m * s)| ≤
      C / Real.sqrt (((2 * m + 1 : ℕ) : ℝ) * p * (1 - p)) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact hC (2 * m + 1) (by exact ⟨m, rfl⟩) (by omega) p hp0 hp1 (x m)
  have part1 : ∀ c : ℝ, Tendsto r atTop (𝓝 c) → Tendsto A atTop (𝓝 (Phi (c * s))) := by
    intro c hc
    have hB : Tendsto (fun m => Phi (r m * s)) atTop (𝓝 (Phi (c * s))) :=
      (Phi_continuousAt (c * s)).tendsto.comp (hc.mul_const s)
    exact tendsto_of_close hB he hAB
  refine ⟨part1, ?_, ?_⟩
  · intro hr
    have hB : Tendsto (fun m => Phi (r m * s)) atTop (𝓝 1) :=
      Phi_tendsto_atTop.comp (hr.atTop_mul_const hs)
    exact tendsto_of_close hB he hAB
  · intro hr
    have := part1 0 hr
    rwa [zero_mul, Phi_zero] at this

end

end Paper
