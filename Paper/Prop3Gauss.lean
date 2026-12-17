import Paper.Statements
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # `𝔼[Φ(c|Z|)] = ½ + arctan(c)/π` (Proposition 3(b), Step 2 of the paper's proof). -/

namespace Paper

open MeasureTheory ProbabilityTheory Set Real
open scoped Topology

noncomputable section

/-- The standard normal density. -/
def phi (z : ℝ) : ℝ := gaussianPDFReal 0 1 z

lemma phi_eq (z : ℝ) : phi z = (√(2 * π))⁻¹ * rexp (-z ^ 2 / 2) := by
  simp [phi, gaussianPDFReal]

lemma phi_nonneg (z : ℝ) : 0 ≤ phi z := gaussianPDFReal_nonneg _ _ _

lemma phi_abs (z : ℝ) : phi |z| = phi z := by simp [phi_eq, sq_abs]

lemma integrable_phi : Integrable phi := integrable_gaussianPDFReal 0 1

lemma Phi_eq_integral (w : ℝ) : Phi w = ∫ x in Iic w, phi x := by
  unfold Phi phi
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      (fun x _ => gaussianPDFReal_nonneg 0 1 x))]

lemma Phi_zero : Phi 0 = 1 / 2 := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hs : (gaussianReal 0 1) {(0 : ℝ)} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton 0
  have h : Phi (-0) = 1 - Phi 0 := by
    unfold Phi
    rw [cdf_eq_real, cdf_eq_real, ← hmap, map_measureReal_apply (by fun_prop) measurableSet_Iic, hmap]
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iic (-0) = Set.Ici 0 := by ext x; simp
    rw [hpre]
    have hae : Set.Ioi (0 : ℝ) =ᵐ[gaussianReal 0 1] Set.Ici 0 := Ioi_ae_eq_Ici' hs
    rw [← measureReal_congr hae, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  rw [neg_zero] at h
  linarith

lemma Phi_nonneg_arg (w : ℝ) : Phi w = 1 / 2 + ∫ x in (0 : ℝ)..w, phi x := by
  have h := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := phi) (a := 0) (b := w)
    integrable_phi.integrableOn integrable_phi.integrableOn
  rw [← Phi_eq_integral, ← Phi_eq_integral, Phi_zero] at h
  linarith

lemma integral_phi_subst (c r : ℝ) :
    ∫ x in (0 : ℝ)..c * r, phi x = ∫ u in (0 : ℝ)..c, r * phi (u * r) := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_right phi hr]
    simp [smul_eq_mul]
    field_simp

/-- `F(z, u) = φ(z) |z| φ(u z) = (2π)⁻¹ |z| exp(-(1+u²) z²/2)`. -/
lemma phi_mul (z u : ℝ) :
    phi z * (|z| * phi (u * |z|)) = (2 * π)⁻¹ * (|z| * rexp (-((1 + u ^ 2) / 2) * z ^ 2)) := by
  rw [phi_eq, phi_eq]
  have h2 : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have e : rexp (-z ^ 2 / 2) * rexp (-(u * |z|) ^ 2 / 2) = rexp (-((1 + u ^ 2) / 2) * z ^ 2) := by
    rw [← Real.exp_add]; congr 1; rw [mul_pow, sq_abs]; ring
  calc (√(2 * π))⁻¹ * rexp (-z ^ 2 / 2) * (|z| * ((√(2 * π))⁻¹ * rexp (-(u * |z|) ^ 2 / 2)))
      = ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) * (|z| * (rexp (-z ^ 2 / 2) * rexp (-(u * |z|) ^ 2 / 2))) := by
        ring
    _ = _ := by rw [h2, e]

lemma integral_abs_mul_exp {b : ℝ} (hb : 0 < b) : ∫ z : ℝ, |z| * rexp (-b * z ^ 2) = 1 / b := by
  have h := integral_comp_abs (f := fun x => x * rexp (-b * x ^ 2))
  simp only [sq_abs] at h
  rw [h]
  have hc := integral_mul_cexp_neg_mul_sq (b := (b : ℂ)) (by simpa using hb)
  have hr : ∫ r : ℝ in Ioi 0, (r : ℂ) * Complex.exp (-(b : ℂ) * (r : ℂ) ^ 2)
      = ((∫ r : ℝ in Ioi 0, r * rexp (-b * r ^ 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1; funext r; push_cast; rfl
  rw [hr] at hc
  have : (∫ r : ℝ in Ioi 0, r * rexp (-b * r ^ 2)) = (2 * b)⁻¹ := by
    have := congrArg Complex.re hc
    simpa using this
  rw [this]; field_simp

lemma integrable_abs_mul_exp {b : ℝ} (hb : 0 < b) : Integrable (fun z : ℝ => |z| * rexp (-b * z ^ 2)) := by
  have := (integrable_mul_exp_neg_mul_sq hb).norm
  refine this.congr (Filter.Eventually.of_forall (fun z => ?_))
  simp [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

lemma inner_integral (u : ℝ) :
    ∫ z : ℝ, (2 * π)⁻¹ * (|z| * rexp (-((1 + u ^ 2) / 2) * z ^ 2)) = 1 / (π * (1 + u ^ 2)) := by
  rw [integral_const_mul, integral_abs_mul_exp (by positivity)]
  field_simp

/-- Step 2 of the proof of Proposition 3(b). -/
theorem expect_Phi_abs {c : ℝ} (hc : 0 ≤ c) :
    ∫ z, Phi (c * |z|) ∂(gaussianReal 0 1) = 1 / 2 + arctan c / π := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have h1 : ∀ z : ℝ, gaussianPDFReal 0 1 z * Phi (c * |z|)
      = phi z / 2 + ∫ u in (0 : ℝ)..c, (2 * π)⁻¹ * (|z| * rexp (-((1 + u ^ 2) / 2) * z ^ 2)) := by
    intro z
    rw [Phi_nonneg_arg, integral_phi_subst, mul_add, ← intervalIntegral.integral_const_mul]
    change phi z * (1 / 2) + _ = _
    congr 1
    · ring
    · refine intervalIntegral.integral_congr (fun u _ => ?_)
      exact phi_mul z u
  simp_rw [h1]
  -- Fubini
  set F : ℝ → ℝ → ℝ := fun z u => (2 * π)⁻¹ * (|z| * rexp (-((1 + u ^ 2) / 2) * z ^ 2)) with hF
  have hInt : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioc 0 c))) := by
    have hH : Integrable (fun z : ℝ => (2 * π)⁻¹ * (|z| * rexp (-(1 / 2) * z ^ 2))) :=
      (integrable_abs_mul_exp (by norm_num)).const_mul _
    have hG : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc 0 c)) :=
      integrable_const _
    refine (hH.mul_prod hG).mono ?_ (Filter.Eventually.of_forall (fun q => ?_))
    · exact (by fun_prop : Continuous (Function.uncurry F)).aestronglyMeasurable
    · simp only [Function.uncurry, hF, mul_one, norm_mul, Real.norm_eq_abs, abs_abs]
      have hpi : 0 < (2 * π)⁻¹ := by positivity
      rw [abs_of_pos hpi, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      gcongr
      nlinarith [sq_nonneg q.2, sq_nonneg q.1]
  have hsw := integral_integral_swap hInt
  have hInt1 : Integrable (fun z => ∫ u in (0 : ℝ)..c, F z u) := by
    have := hInt.integral_prod_left
    refine this.congr (Filter.Eventually.of_forall (fun z => ?_))
    simp only [Function.uncurry]
    rw [intervalIntegral.integral_of_le hc]
  have hone : ∫ x, phi x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  rw [integral_add (integrable_phi.div_const 2) hInt1, integral_div, hone]
  have h2 : ∫ z, ∫ u in (0 : ℝ)..c, F z u = ∫ u in (0 : ℝ)..c, 1 / (π * (1 + u ^ 2)) := by
    simp_rw [intervalIntegral.integral_of_le hc]
    rw [hsw]
    refine setIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
    exact inner_integral u
  rw [h2]
  have h3 : ∫ u in (0 : ℝ)..c, 1 / (π * (1 + u ^ 2)) = π⁻¹ * ∫ u in (0 : ℝ)..c, 1 / (1 + u ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    field_simp
  rw [h3, integral_one_div_one_add_sq, arctan_zero]
  ring

end

end Paper
