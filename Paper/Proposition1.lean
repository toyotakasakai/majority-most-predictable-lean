import Paper.Statements
import Paper.Proofs

/-! # Proposition 1 (Dictatorship). -/

namespace Paper

open Finset

noncomputable section

variable {n : ℕ}

/-- `g(x) = 𝔼_p[d(Y) | X = x]`. -/
def gF (p : ℝ) (d : Seen n → ℝ) (x : Votes n) : ℝ := ∑ y, d y * condProb p y x

lemma seeProb_sum (p : ℝ) {a : SignType} (ha : a ≠ 0) (φ : SignType → ℝ) :
    ∑ b, φ b * seeProb p a b = φ a * p + φ 0 * (1 - p) := by
  rw [sum_signType]
  rcases (show a = 1 ∨ a = -1 by rcases a with _ | _ | _ <;> simp_all) with rfl | rfl <;>
    simp [seeProb] <;> ring

/-- The marginal law of the seen vote `Y_j`. -/
lemma marginal (p : ℝ) (x : Votes n) (j : Fin n) (φ : SignType → ℝ) :
    ∑ y : Seen n, φ (y j) * condProb p y x = φ (x.1 j) * p + φ 0 * (1 - p) := by
  classical
  let h : Fin n → SignType → ℝ := fun i b =>
    if i = j then φ b * seeProb p (x.1 i) b else seeProb p (x.1 i) b
  have key : ∀ y : Seen n, φ (y j) * condProb p y x = ∏ i, h i (y i) := by
    intro y
    unfold condProb
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j) (fun i => h i (y i))]
    simp only [h, if_pos rfl]
    rw [mul_assoc]
    congr 2
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have : i ≠ j := by simpa using hi
    simp [this]
  simp_rw [key]
  rw [← Fintype.prod_sum h]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j)]
  have h1 : ∀ i ∈ Finset.univ \ {j}, ∑ b, h i b = 1 := by
    intro i hi
    have : i ≠ j := by simpa using hi
    simp only [h, if_neg this]
    have := seeProb_sum p (x.2 i) (fun _ => 1)
    simp only [one_mul] at this
    rw [this]; ring
  rw [Finset.prod_eq_one h1, mul_one]
  simp only [h, if_pos rfl]
  exact seeProb_sum p (x.2 j) φ

lemma condProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Seen n) (x : Votes n) :
    0 ≤ condProb p y x :=
  Finset.prod_nonneg (fun i _ => by unfold seeProb; split_ifs <;> linarith)

/-- Changing one vote moves `g` by at most `2p`. -/
lemma gF_flip {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {d : Seen n → ℝ} (hd : IsForecast d)
    (x x' : Votes n) (j : Fin n) (hj : x'.1 j = -x.1 j) (ho : ∀ i, i ≠ j → x'.1 i = x.1 i) :
    |gF p d x - gF p d x'| ≤ 2 * p := by
  let τ : Seen n ≃ Seen n :=
    { toFun := fun y => Function.update y j (-y j)
      invFun := fun y => Function.update y j (-y j)
      left_inv := fun y => by funext i; by_cases h : i = j <;> simp [h]
      right_inv := fun y => by funext i; by_cases h : i = j <;> simp [h] }
  have hP : ∀ y, condProb p (τ y) x' = condProb p y x := by
    intro y
    unfold condProb
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j)
        (fun i => seeProb p (x.1 i) (y i))]
    congr 1
    · show seeProb p (x'.1 j) (Function.update y j (-y j) j) = _
      rw [Function.update_self, hj, seeProb_neg, neg_neg]
    · refine Finset.prod_congr rfl (fun i hi => ?_)
      have : i ≠ j := by simpa using hi
      show seeProb p (x'.1 i) (Function.update y j (-y j) i) = _
      rw [Function.update_of_ne this, ho i this]
  have h2 : gF p d x' = ∑ y, d (τ y) * condProb p y x := by
    have := Fintype.sum_equiv τ (fun y => d (τ y) * condProb p (τ y) x')
      (fun z => d z * condProb p z x') (fun y => rfl)
    unfold gF
    rw [← this]
    exact Finset.sum_congr rfl (fun y _ => by rw [hP])
  have hterm : ∀ y : Seen n, |(d y - d (τ y)) * condProb p y x|
      ≤ 2 * ((if y j = 0 then (0:ℝ) else 1) * condProb p y x) := by
    intro y
    rw [abs_mul, abs_of_nonneg (condProb_nonneg hp0 hp1 y x)]
    by_cases hy : y j = 0
    · have : τ y = y := by
        show Function.update y j (-y j) = y
        funext i
        by_cases h : i = j
        · subst h; simp [hy]
        · simp [Function.update_of_ne h]
      simp [this, hy]
    · rw [if_neg hy, one_mul]
      have h1 := hd y
      have h3 := hd (τ y)
      have : |d y - d (τ y)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [condProb_nonneg hp0 hp1 y x]
  have hsum := marginal p x j (fun b => if b = 0 then (0:ℝ) else 1)
  rw [show gF p d x - gF p d x' = ∑ y, (d y - d (τ y)) * condProb p y x by
    rw [h2]; unfold gF; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun y _ => by ring)]
  calc _ ≤ ∑ y, |(d y - d (τ y)) * condProb p y x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, 2 * ((if y j = 0 then (0:ℝ) else 1) * condProb p y x) :=
        Finset.sum_le_sum (fun y _ => hterm y)
    _ = 2 * p := by rw [← Finset.mul_sum, hsum]; simp [x.2 j]

/-- The list whose first `k` votes are `-1` and the rest `1`. -/
def zk (n k : ℕ) : Votes n :=
  ⟨fun i => if (i : ℕ) < k then -1 else 1, fun i => by dsimp only; split_ifs <;> decide⟩

lemma same_sign {a b p : ℝ} (hp : 0 ≤ p) (ha : p < |a|) (hb : p < |b|) (hab : |a - b| ≤ 2 * p) :
    0 < a * b := by
  have hab' := abs_le.mp hab
  rcases le_or_gt 0 a with h1 | h1 <;> rcases le_or_gt 0 b with h2 | h2
  · rw [abs_of_nonneg h1] at ha; rw [abs_of_nonneg h2] at hb
    exact mul_pos (by linarith) (by linarith)
  · rw [abs_of_nonneg h1] at ha; rw [abs_of_neg h2] at hb; linarith [hab'.2]
  · rw [abs_of_neg h1] at ha; rw [abs_of_nonneg h2] at hb; linarith [hab'.1]
  · exact mul_pos_of_neg_of_neg h1 h2

/-- Step 3 of the proof: some `x` has `f(x) 𝔼[d(Y) | X = x] ≤ p`. -/
lemma exists_low {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : Votes n → ℝ} (hf : IsRule f)
    (hfn : Neutral f) {d : Seen n → ℝ} (hd : IsForecast d) : ∃ x, f x * gF p d x ≤ p := by
  by_contra h
  push_neg at h
  have hbig : ∀ x, p < |gF p d x| ∧ 0 < f x * gF p d x := by
    intro x
    have h0 := h x
    have hf1 : |f x| ≤ 1 := abs_le.mpr ⟨(hf x).1, (hf x).2⟩
    refine ⟨?_, by linarith⟩
    calc p < f x * gF p d x := h0
      _ ≤ |f x * gF p d x| := le_abs_self _
      _ = |f x| * |gF p d x| := abs_mul _ _
      _ ≤ 1 * |gF p d x| := mul_le_mul_of_nonneg_right hf1 (abs_nonneg _)
      _ = _ := one_mul _
  have hstep : ∀ k, k ≤ n → 0 < gF p d (zk n 0) * gF p d (zk n k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 := (hbig (zk n 0)).1
      refine mul_self_pos.mpr (fun h00 => ?_)
      rw [h00, abs_zero] at h0; linarith
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have adj := gF_flip hp0 hp1 hd (zk n k) (zk n (k+1)) ⟨k, by omega⟩
        (by simp [zk]) (fun i hi => by
          have : (i : ℕ) ≠ k := fun h' => hi (Fin.ext h')
          simp only [zk]
          by_cases hik : (i : ℕ) < k
          · rw [if_pos hik, if_pos (by omega)]
          · rw [if_neg hik, if_neg (by omega)])
      have hs := same_sign hp0 (hbig (zk n k)).1 (hbig (zk n (k+1))).1 adj
      have hk2 : 0 < gF p d (zk n k) * gF p d (zk n k) := by
        have h0 := (hbig (zk n k)).1
        refine mul_self_pos.mpr (fun h00 => ?_)
        rw [h00, abs_zero] at h0; linarith
      have e : gF p d (zk n 0) * gF p d (zk n k) * (gF p d (zk n k) * gF p d (zk n (k+1)))
          = gF p d (zk n 0) * gF p d (zk n (k+1)) * (gF p d (zk n k) * gF p d (zk n k)) := by ring
      have hm := mul_pos ih' hs
      rw [e] at hm
      exact (mul_pos_iff_of_pos_right hk2).mp hm
  have hn := hstep n le_rfl
  have hneg : zk n n = negV (zk n 0) := by
    apply Subtype.ext; funext i
    simp [zk, negV]
  have hf0 := (hbig (zk n 0)).2
  have hfn' := (hbig (zk n n)).2
  rw [hneg, hfn (zk n 0), ← hneg] at hfn'
  nlinarith [mul_nonneg (mul_self_nonneg (f (zk n 0))) hn.le, mul_pos hf0 hfn']

/-- Step 3: `V_p(f) ≤ (1+p)/2` for every neutral rule. -/
lemma guar_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : Votes n → ℝ} (hf : IsRule f)
    (hfn : Neutral f) {v : ℝ} (hv : v ∈ guarSet p f) : v ≤ (1 + p) / 2 := by
  obtain ⟨d, hd, hl⟩ := hv
  obtain ⟨x, hx⟩ := exists_low hp0 hp1 hf hfn hd
  have := hl.2 ⟨x, rfl⟩
  have e : accuracy p f d x = (1 + f x * gF p d x) / 2 := rfl
  linarith

lemma dictator_isRule (i : Fin n) : IsRule (dictator i) := by
  intro x; rcases vote_cases x i with h | h <;> simp [dictator, h]

lemma dictator_neutral (i : Fin n) : Neutral (dictator i) := by
  intro x; simp [dictator, negV]

theorem proposition1 : Proposition1 := by
  intro n _ _ p hp0 hp1
  refine ⟨fun f hf hfn => ?_, fun i => ?_⟩
  · obtain ⟨v, hv⟩ := guarSet_exists p f
    exact ⟨v, hv, guar_bound hp0.le hp1.le hf hfn hv.1⟩
  · refine ⟨?_, fun v hv => guar_bound hp0.le hp1.le (dictator_isRule i) (dictator_neutral i) hv⟩
    let d : Seen n → ℝ := fun y => ((y i : SignType) : ℝ)
    have hacc : ∀ x, accuracy p (dictator i) d x = (1 + p) / 2 := by
      intro x
      have hm := marginal p x i (fun b => ((b : SignType) : ℝ))
      unfold accuracy dictator
      simp only [d]
      rw [hm]
      rcases vote_cases x i with h | h <;> simp [h]
    refine ⟨d, fun y => ?_, ⟨⟨allOnes n, hacc _⟩, ?_⟩⟩
    · rcases (show y i = 0 ∨ y i = 1 ∨ y i = -1 by rcases y i with _ | _ | _ <;> simp) with h | h | h <;>
        simp [d, h]
    · rintro _ ⟨x, rfl⟩; rw [hacc x]

end

end Paper
