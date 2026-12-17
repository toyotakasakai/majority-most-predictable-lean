import Paper.Statements
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.RealVectorSpace

namespace Paper

open Finset

noncomputable section

/-! ## Part 1. The counting function `Kf` and the key monotonicity (replaces Lemma 1). -/

/-- Per-voter weight: zero at the non-vote `0`, otherwise `seeProb`. -/
def wt (p : ℝ) (a b : SignType) : ℝ := if a = 0 then 0 else seeProb p a b

/-- `Kf n p y v = Σ_{x ∈ {-1,1}^n, s(x) = v} P(y | x)`, written over all `x : Fin n → SignType`. -/
def Kf (n : ℕ) (p : ℝ) (y : Fin n → SignType) (v : ℤ) : ℝ :=
  ∑ x : Fin n → SignType, if (∑ i, ((x i : SignType) : ℤ)) = v then ∏ i, wt p (x i) (y i) else 0

lemma sum_signType {M : Type*} [AddCommMonoid M] (g : SignType → M) :
    ∑ a, g a = g 0 + (g (-1) + g 1) := by
  have : (Finset.univ : Finset SignType) = {0, -1, 1} := by decide
  rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

lemma sum_fin_succ_fun {M : Type*} [AddCommMonoid M] {n : ℕ} (F : (Fin (n+1) → SignType) → M) :
    ∑ x, F x = ∑ a : SignType, ∑ x' : Fin n → SignType, F (Fin.cons a x') := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ => SignType)).symm _ _
    (fun x => by simp [Fin.consEquiv])

lemma Kf_zero (p : ℝ) (y : Fin 0 → SignType) (v : ℤ) : Kf 0 p y v = if v = 0 then 1 else 0 := by
  unfold Kf
  rw [Fintype.sum_unique]
  by_cases h : v = 0 <;> simp [h, eq_comm]

lemma Kf_succ (n : ℕ) (p : ℝ) (y : Fin (n+1) → SignType) (v : ℤ) :
    Kf (n+1) p y v = wt p 1 (y 0) * Kf n p (Fin.tail y) (v - 1)
      + wt p (-1) (y 0) * Kf n p (Fin.tail y) (v + 1) := by
  unfold Kf
  rw [sum_fin_succ_fun, sum_signType]
  simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum]
  have h0 : wt p 0 (y 0) = 0 := by simp [wt]
  simp only [h0, zero_mul, ite_self, Finset.sum_const_zero, zero_add]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : (∑ i, ((x i : SignType) : ℤ)) = v - 1
    · rw [if_pos (by simp; omega), if_pos h]; rfl
    · rw [if_neg (by simp; omega), if_neg h, mul_zero]
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : (∑ i, ((x i : SignType) : ℤ)) = v + 1
    · rw [if_pos (by simp; omega), if_pos h]; rfl
    · rw [if_neg (by simp; omega), if_neg h, mul_zero]

lemma Kf_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin n → SignType) (v : ℤ) :
    0 ≤ Kf n p y v := by
  unfold Kf
  refine Finset.sum_nonneg (fun x _ => ?_)
  split_ifs
  · refine Finset.prod_nonneg (fun i _ => ?_)
    unfold wt seeProb; split_ifs <;> linarith
  · exact le_refl _

lemma abs_pair (a b : ℤ) (h : |a| ≤ |b|) (he : Even (a - b)) :
    (|a-1| ≤ |b-1| ∧ |a+1| ≤ |b+1|) ∨ (|a-1| ≤ |b+1| ∧ |a+1| ≤ |b-1|) := by
  obtain ⟨k, hk⟩ := he
  rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
  rcases abs_cases (a-1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (b-1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases (a+1) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rcases abs_cases (b+1) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
  simp only [ha, hb, h1, h2, h3, h4] at * <;> omega

/-- Key monotonicity: `Kf` decreases in the distance `|v - s(y)|` (same parity). -/
theorem Kf_mono (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (y : Fin n → SignType) (v w : ℤ),
      |v - ∑ i, ((y i : SignType) : ℤ)| ≤ |w - ∑ i, ((y i : SignType) : ℤ)| → Even (v - w) →
      Kf n p y w ≤ Kf n p y v := by
  induction n with
  | zero =>
    intro y v w h he
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h
    rw [Kf_zero, Kf_zero]
    by_cases hw : w = 0
    · have : v = 0 := by rw [hw] at h; simpa using h
      simp [hw, this]
    · rw [if_neg hw]; split_ifs <;> norm_num
  | succ n ih =>
    intro y v w h he
    rw [Fin.sum_univ_succ] at h
    rw [Kf_succ, Kf_succ]
    set s' := ∑ i : Fin n, ((y (Fin.succ i) : SignType) : ℤ) with hs'
    have hs : ∑ i, ((Fin.tail y i : SignType) : ℤ) = s' := rfl
    have hwp : ∀ a : SignType, a ≠ 0 → 0 ≤ wt p a (y 0) := by
      intro a ha; unfold wt seeProb; split_ifs <;> linarith
    rcases (show y 0 = 0 ∨ y 0 = 1 ∨ y 0 = -1 by rcases y 0 with _ | _ | _ <;> simp) with h0 | h0 | h0
    · -- vote 0 not seen
      rw [h0] at h ⊢
      simp only [SignType.coe_zero, zero_add] at h
      have e1 : wt p 1 0 = 1 - p := by simp [wt, seeProb]
      have e2 : wt p (-1) 0 = 1 - p := by simp [wt, seeProb]
      rw [e1, e2, ← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have hev : Even ((v - s') - (w - s')) := by simpa using he
      rcases abs_pair (v - s') (w - s') h hev with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact add_le_add (ih _ _ _ (by rw [hs]; convert h1 using 2 <;> ring)
            (by obtain ⟨k, hk⟩ := he; exact ⟨k, by omega⟩))
          (ih _ _ _ (by rw [hs]; convert h2 using 2 <;> ring)
            (by obtain ⟨k, hk⟩ := he; exact ⟨k, by omega⟩))
      · rw [add_comm (Kf n p (Fin.tail y) (w - 1))]
        exact add_le_add (ih _ _ _ (by rw [hs]; convert h1 using 2 <;> ring)
            (by obtain ⟨k, hk⟩ := he; exact ⟨k - 1, by omega⟩))
          (ih _ _ _ (by rw [hs]; convert h2 using 2 <;> ring)
            (by obtain ⟨k, hk⟩ := he; exact ⟨k + 1, by omega⟩))
    · rw [h0] at h ⊢
      have e2 : wt p (-1) 1 = 0 := by simp [wt, seeProb]
      rw [e2, zero_mul, zero_mul, add_zero, add_zero]
      refine mul_le_mul_of_nonneg_left (ih _ _ _ ?_ ?_) (by simp [wt, seeProb]; linarith)
      · rw [hs]; convert h using 2 <;> simp <;> ring
      · obtain ⟨k, hk⟩ := he; exact ⟨k, by omega⟩
    · rw [h0] at h ⊢
      have e1 : wt p 1 (-1) = 0 := by simp [wt, seeProb]
      rw [e1, zero_mul, zero_mul, zero_add, zero_add]
      refine mul_le_mul_of_nonneg_left (ih _ _ _ ?_ ?_) (by simp [wt, seeProb]; linarith)
      · rw [hs]; convert h using 2 <;> simp <;> ring
      · obtain ⟨k, hk⟩ := he; exact ⟨k, by omega⟩

/-! ## Part 2. Basic facts about votes. -/

variable {n : ℕ}

lemma vote_cases (x : Votes n) (i : Fin n) : x.1 i = 1 ∨ x.1 i = -1 := by
  have := x.2 i
  rcases h : x.1 i with _ | _ | _ <;> simp_all

lemma sumV_negV (x : Votes n) : sumV (negV x) = -sumV x := by
  simp [sumV, negV, Finset.sum_neg_distrib]

lemma negV_negV (x : Votes n) : negV (negV x) = x := by
  apply Subtype.ext; funext i; simp [negV]

/-- Negation as an equivalence of `Votes n`. -/
def negEquiv (n : ℕ) : Votes n ≃ Votes n where
  toFun := negV
  invFun := negV
  left_inv := negV_negV
  right_inv := negV_negV

/-- Permuting voters as an equivalence. -/
def permEquiv (σ : Equiv.Perm (Fin n)) : Votes n ≃ Votes n where
  toFun := permV σ
  invFun := permV σ.symm
  left_inv x := by apply Subtype.ext; funext i; simp [permV]
  right_inv x := by apply Subtype.ext; funext i; simp [permV]

lemma sumV_permV (σ : Equiv.Perm (Fin n)) (x : Votes n) : sumV (permV σ x) = sumV x := by
  unfold sumV permV
  exact Equiv.sum_comp σ (fun i => ((x.1 i : SignType) : ℤ))

/-- Number of `+1` votes. -/
def pos (x : Votes n) : ℕ := (Finset.univ.filter (fun i => x.1 i = 1)).card

lemma sumV_eq_pos (x : Votes n) : sumV x + n = 2 * (pos x : ℤ) := by
  unfold sumV pos
  have : ∀ i, ((x.1 i : SignType) : ℤ) + 1 = 2 * (if x.1 i = 1 then 1 else 0) := by
    intro i; rcases vote_cases x i with h | h <;> simp [h]
  have h2 : ∑ i, (((x.1 i : SignType) : ℤ) + 1) = ∑ i, 2 * (if x.1 i = 1 then (1:ℤ) else 0) :=
    Finset.sum_congr rfl (fun i _ => this i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at h2
  simpa using h2

lemma sumV_odd (hn : Odd n) (x : Votes n) : sumV x ≠ 0 := by
  intro h
  have := sumV_eq_pos x
  obtain ⟨k, hk⟩ := hn
  rw [h] at this
  have h3 : (n : ℤ) = 2 * k + 1 := by exact_mod_cast hk
  omega

lemma card_neg_fiber (x : Votes n) :
    (Finset.univ.filter (fun i => x.1 i = -1)).card = n - pos x := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x.1 i = 1)
  have : Finset.univ.filter (fun i => ¬ x.1 i = 1) = Finset.univ.filter (fun i => x.1 i = -1) := by
    ext i; rcases vote_cases x i with h | h <;> simp [h]
  rw [this, Finset.card_univ, Fintype.card_fin] at h
  unfold pos; omega

/-- Two lists with the same sum differ by a permutation of the voters. -/
lemma exists_perm_of_sumV_eq (x x' : Votes n) (h : sumV x = sumV x') :
    ∃ σ : Equiv.Perm (Fin n), x' = permV σ x := by
  have hpos : pos x = pos x' := by
    have h1 := sumV_eq_pos x; have h2 := sumV_eq_pos x'; omega
  have hcard : ∀ c : SignType, Fintype.card {i // x'.1 i = c} = Fintype.card {i // x.1 i = c} := by
    intro c
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rcases (show c = 0 ∨ c = 1 ∨ c = -1 by rcases c with _ | _ | _ <;> simp) with hc | hc | hc
    · subst hc
      have e1 : Finset.univ.filter (fun i => x'.1 i = 0) = ∅ := by
        ext i; simp [x'.2 i]
      have e2 : Finset.univ.filter (fun i => x.1 i = 0) = ∅ := by
        ext i; simp [x.2 i]
      rw [e1, e2]
    · subst hc; exact hpos.symm
    · subst hc; rw [card_neg_fiber, card_neg_fiber, hpos]
  let e : ∀ c : SignType, {i // x'.1 i = c} ≃ {i // x.1 i = c} :=
    fun c => Fintype.equivOfCardEq (hcard c)
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  apply Subtype.ext; funext i
  simp only [permV]
  exact (Equiv.ofFiberEquiv_map e i).symm

/-- A list with all votes `1` (used only to show that `Votes n` is nonempty). -/
def allOnes (n : ℕ) : Votes n := ⟨fun _ => 1, fun _ => one_ne_zero⟩

/-! ## Part 3. The bridge between `Votes`-sums and `Kf`, and the sign lemma. -/

lemma seeProb_neg (p : ℝ) (a b : SignType) : seeProb p (-a) b = seeProb p a (-b) := by
  unfold seeProb
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp <;> decide

/-- `Kv p y u = Σ_{x : s(x) = u} P(y | x)`. -/
def Kv (p : ℝ) (y : Seen n) (u : ℤ) : ℝ := ∑ x : Votes n, if sumV x = u then condProb p y x else 0

lemma Kv_eq_Kf (p : ℝ) (y : Seen n) (u : ℤ) : Kv p y u = Kf n p y u := by
  unfold Kv Kf
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : Fin n → SignType => ∀ i, x i ≠ 0)]
  have h2 : ∑ x : {x : Fin n → SignType // ¬ ∀ i, x i ≠ 0},
      (if (∑ i, ((x.1 i : SignType) : ℤ)) = u then ∏ i, wt p (x.1 i) (y i) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun x _ => ?_)
    obtain ⟨i, hi⟩ : ∃ i, x.1 i = 0 := by simpa using x.2
    split_ifs
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [wt, hi])
    · rfl
  rw [h2, add_zero]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  unfold sumV condProb
  split_ifs
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [wt, x.2 i]
  · rfl

/-- `D p y u = Σ_{x : s(x) = u} (P(y | x) - P(y | -x))`. -/
def Dl (p : ℝ) (y : Seen n) (u : ℤ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Votes n => sumV x = u), (condProb p y x - condProb p y (negV x))

lemma Dl_eq (p : ℝ) (y : Seen n) (u : ℤ) : Dl p y u = Kv p y u - Kv p y (-u) := by
  unfold Dl Kv
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  refine Finset.sum_nbij' negV negV ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [sumV_negV, hx]
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [sumV_negV, hx, neg_neg]
  · intro x _; exact negV_negV x
  · intro x _; exact negV_negV x
  · intro x _; rfl

lemma Kv_le_of_mul_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Seen n) (u : ℤ)
    (h : 0 ≤ u * sumS y) : Kv p y (-u) ≤ Kv p y u := by
  rw [Kv_eq_Kf, Kv_eq_Kf]
  refine Kf_mono n hp0 hp1 y u (-u) ?_ ⟨u, by ring⟩
  change |u - sumS y| ≤ |-u - sumS y|
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 (sumS y) with hs | hs
  · rw [abs_le]; constructor <;>
      rcases abs_cases (-u - sumS y) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> nlinarith
  · have : u * sumS y = 0 := le_antisymm (by nlinarith) h
    rcases mul_eq_zero.mp this with h0 | h0 <;> simp [h0, abs_neg, abs_sub_comm]
  · have : u * sumS y = 0 := le_antisymm (by nlinarith) h
    rcases mul_eq_zero.mp this with h0 | h0 <;> simp [h0, abs_neg, abs_sub_comm]
  · rw [abs_le]; constructor <;>
      rcases abs_cases (-u - sumS y) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> nlinarith

/-- `sgn'(u)`: `1` if `u > 0`, else `-1` (the value of `M_n` on lists with sum `u`). -/
def sg (u : ℤ) : ℝ := if 0 < u then 1 else -1

/-- The sign lemma: `d*(y) · sgn'(u) · D(u, y) = |D(u, y)|`. -/
lemma dstar_sg_Dl {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Seen n) (u : ℤ) :
    sampleMajority y * sg u * Dl p y u = |Dl p y u| := by
  rw [Dl_eq]
  have A := Kv_le_of_mul_nonneg hp0 hp1 y u
  have B := Kv_le_of_mul_nonneg hp0 hp1 y (-u)
  rw [neg_neg] at B
  unfold sampleMajority sg
  rcases lt_trichotomy 0 (sumS y) with hs | hs | hs
  · rw [if_pos hs]
    by_cases hu : 0 < u
    · rw [if_pos hu, abs_of_nonneg (by linarith [A (by positivity)])]; ring
    · rw [if_neg hu, abs_of_nonpos (by linarith [B (by nlinarith)])]; ring
  · rw [← hs, if_neg (lt_irrefl _), if_pos rfl]
    have h1 := A (by rw [← hs]; simp)
    have h2 := B (by rw [← hs]; simp)
    rw [show Kv p y u - Kv p y (-u) = 0 by linarith]; simp
  · rw [if_neg (by omega), if_neg (by omega)]
    by_cases hu : 0 < u
    · rw [if_pos hu, abs_of_nonpos (by linarith [B (by nlinarith)])]; ring
    · rw [if_neg hu, abs_of_nonneg (by linarith [A (by nlinarith)])]; ring

/-! ## Part 4. Formula (2), the level-set grouping, and the main pointwise inequality. -/

/-- `c_f(y) = Σ_x μ(x) f(x) P(y | x)`. -/
def cf (p : ℝ) (f μ : Votes n → ℝ) (y : Seen n) : ℝ := ∑ x, μ x * f x * condProb p y x

lemma expAcc_eq (p : ℝ) (f μ : Votes n → ℝ) (d : Seen n → ℝ) :
    expectedAccuracy p f μ d = (1 + ∑ y, d y * cf p f μ y) / 2 := by
  unfold expectedAccuracy cf
  rw [Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => by ring)

/-- Formula (2): `V_p(f, μ) = ½ + ½ Σ_y |c_f(y)|`, and it is attained. -/
lemma predSet_isGreatest (p : ℝ) (f μ : Votes n → ℝ) :
    IsGreatest (predSet p f μ) ((1 + ∑ y, |cf p f μ y|) / 2) := by
  constructor
  · refine ⟨fun y => if 0 ≤ cf p f μ y then 1 else -1, ?_, ?_⟩
    · intro y; dsimp only; split_ifs <;> norm_num
    · rw [expAcc_eq]
      congr 2
      refine Finset.sum_congr rfl (fun y _ => ?_)
      split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
  · rintro v ⟨d, hd, rfl⟩
    rw [expAcc_eq]
    have : ∑ y, d y * cf p f μ y ≤ ∑ y, |cf p f μ y| := by
      refine Finset.sum_le_sum (fun y _ => ?_)
      calc d y * cf p f μ y ≤ |d y * cf p f μ y| := le_abs_self _
        _ = |d y| * |cf p f μ y| := abs_mul _ _
        _ ≤ 1 * |cf p f μ y| := by
            gcongr; exact abs_le.mpr ⟨(hd y).1, (hd y).2⟩
        _ = |cf p f μ y| := one_mul _
    linarith

lemma cf_pair (p : ℝ) (f μ : Votes n → ℝ) (hneg : ∀ x, μ (negV x) * f (negV x) = -(μ x * f x))
    (y : Seen n) :
    cf p f μ y = (∑ x, μ x * f x * (condProb p y x - condProb p y (negV x))) / 2 := by
  have h : ∑ x, μ x * f x * condProb p y (negV x) = -cf p f μ y := by
    unfold cf
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (negEquiv n) _ _ (fun x => ?_)
    simp only [negEquiv, Equiv.coe_fn_mk, negV_negV, hneg]; ring
  have : ∑ x, μ x * f x * (condProb p y x - condProb p y (negV x)) = 2 * cf p f μ y := by
    simp only [mul_sub, Finset.sum_sub_distrib, h]
    unfold cf; ring
  rw [this]; ring

/-- A representative list with sum `u`. -/
def rep (n : ℕ) (u : ℤ) : Votes n :=
  if h : ∃ x : Votes n, sumV x = u then h.choose else allOnes n

lemma sumV_rep {u : ℤ} (h : u ∈ Finset.univ.image (sumV (n := n))) : sumV (rep n u) = u := by
  have h' : ∃ x : Votes n, sumV x = u := by simpa using h
  unfold rep; rw [dif_pos h']; exact h'.choose_spec

lemma level_sum (G Δ : Votes n → ℝ) (hG : ∀ x x', sumV x = sumV x' → G x = G x') :
    ∑ x, G x * Δ x = ∑ u ∈ Finset.univ.image (sumV (n := n)),
      G (rep n u) * ∑ x ∈ Finset.univ.filter (fun x : Votes n => sumV x = u), Δ x := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := sumV) (t := Finset.univ.image (sumV (n := n)))
    (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rw [hG x (rep n u) (by rw [hx, sumV_rep hu])]

lemma cf_level (p : ℝ) (f μ : Votes n → ℝ)
    (hneg : ∀ x, μ (negV x) * f (negV x) = -(μ x * f x))
    (hG : ∀ x x', sumV x = sumV x' → μ x * f x = μ x' * f x') (y : Seen n) :
    cf p f μ y = (∑ u ∈ Finset.univ.image (sumV (n := n)), μ (rep n u) * f (rep n u) * Dl p y u) / 2 := by
  rw [cf_pair p f μ hneg, level_sum (fun x => μ x * f x) _ hG]
  rfl

lemma majority_isRule : IsRule (majority n) := by
  intro x; unfold majority; split_ifs <;> norm_num

lemma majority_anonymous : Anonymous (majority n) := by
  intro x x' h; unfold majority; rw [h]

lemma majority_neutral (hn : Odd n) : Neutral (majority n) := by
  intro x; unfold majority; rw [sumV_negV]
  have := sumV_odd hn x
  by_cases h : 0 < sumV x
  · rw [if_neg (by omega), if_pos h]
  · rw [if_pos (by omega), if_neg h]; norm_num

lemma sym_anon_level {f μ : Votes n → ℝ} (hμ : Symmetric μ) (hf : Anonymous f) :
    ∀ x x', sumV x = sumV x' → μ x * f x = μ x' * f x' := by
  intro x x' h
  obtain ⟨σ, rfl⟩ := exists_perm_of_sumV_eq x x' h
  rw [hμ.1, hf x (permV σ x) h]

lemma sym_neutral_neg {f μ : Votes n → ℝ} (hμ : Symmetric μ) (hf : Neutral f) :
    ∀ x, μ (negV x) * f (negV x) = -(μ x * f x) := by
  intro x; rw [hμ.2, hf]; ring

/-- Main pointwise inequality: `|c_f(y)| ≤ d*(y) · c_{M_n}(y)`. -/
theorem abs_cf_le (hn : Odd n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f μ : Votes n → ℝ} (hfr : IsRule f) (hfa : Anonymous f) (hfn : Neutral f)
    (hμd : IsDistribution μ) (hμ : Symmetric μ) (y : Seen n) :
    |cf p f μ y| ≤ sampleMajority y * cf p (majority n) μ y := by
  rw [cf_level p f μ (sym_neutral_neg hμ hfn) (sym_anon_level hμ hfa),
    cf_level p (majority n) μ (sym_neutral_neg hμ (majority_neutral hn))
      (sym_anon_level hμ majority_anonymous)]
  rw [abs_div, abs_two, mul_div_assoc', Finset.mul_sum]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun u hu => ?_))
  have hM : majority n (rep n u) = sg u := by
    unfold majority sg; rw [sumV_rep hu]
  rw [hM, abs_mul, abs_mul]
  have e : sampleMajority y * (μ (rep n u) * sg u * Dl p y u)
      = μ (rep n u) * (sampleMajority y * sg u * Dl p y u) := by ring
  rw [e, dstar_sg_Dl hp0 hp1, abs_of_nonneg (hμd.1 _)]
  have : |f (rep n u)| ≤ 1 := abs_le.mpr (hfr _)
  have h0 : 0 ≤ μ (rep n u) * |Dl p y u| := mul_nonneg (hμd.1 _) (abs_nonneg _)
  nlinarith [abs_nonneg (Dl p y u), hμd.1 (rep n u)]

/-! ## Part 5. Theorem 1(a). -/

/-- The seen list with only voter `i0` seen, voting `1`. -/
def e0 (i0 : Fin n) : Seen n := fun i => if i = i0 then 1 else 0

lemma condProb_e0 (p : ℝ) (i0 : Fin n) (x : Votes n) :
    condProb p (e0 i0) x = (if x.1 i0 = 1 then 1 else 0) * (p * (1 - p) ^ (n - 1)) := by
  unfold condProb
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i0)]
  have h1 : ∏ i ∈ Finset.univ \ {i0}, seeProb p (x.1 i) (e0 i0 i) = (1 - p) ^ (n - 1) := by
    rw [Finset.prod_congr rfl (g := fun _ => 1 - p), Finset.prod_const]
    · congr 1
      rw [Finset.card_sdiff_of_subset (by simp), Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton]
    · intro i hi
      have : i ≠ i0 := by simpa using hi
      simp [seeProb, e0, this, (x.2 i).symm]
  rw [h1]
  simp only [e0, if_true, seeProb]
  rcases vote_cases x i0 with h | h <;> simp [h]

lemma sum_ind_eq (G : Votes n → ℝ) (hG : ∀ (σ : Equiv.Perm (Fin n)) x, G (permV σ x) = G x)
    (i0 i : Fin n) :
    ∑ x, G x * (if x.1 i = 1 then 1 else 0) = ∑ x, G x * (if x.1 i0 = 1 then 1 else 0) := by
  refine Fintype.sum_equiv (permEquiv (Equiv.swap i0 i)) _ _ (fun x => ?_)
  simp only [permEquiv, Equiv.coe_fn_mk]
  rw [hG]
  simp [permV, Equiv.swap_apply_left]

lemma sum_ind_avg (G : Votes n → ℝ) (hG : ∀ (σ : Equiv.Perm (Fin n)) x, G (permV σ x) = G x)
    (hneg : ∀ x, G (negV x) = -G x) (i0 : Fin n) :
    (n : ℝ) * ∑ x, G x * (if x.1 i0 = 1 then 1 else 0) = (∑ x, G x * (sumV x : ℝ)) / 2 := by
  have hsum0 : ∑ x, G x = 0 := by
    have : ∑ x, G x = -∑ x, G x := by
      rw [← Finset.sum_neg_distrib]
      exact Fintype.sum_equiv (negEquiv n) _ _ (fun x => by
        simp only [negEquiv, Equiv.coe_fn_mk, hneg, neg_neg])
    linarith
  have h1 : (n : ℝ) * ∑ x, G x * (if x.1 i0 = 1 then 1 else 0)
      = ∑ i : Fin n, ∑ x, G x * (if x.1 i = 1 then 1 else 0) := by
    rw [Finset.sum_congr rfl (fun i _ => sum_ind_eq G hG i0 i), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ x : Votes n, ∑ i, G x * (if x.1 i = 1 then (1:ℝ) else 0) = G x * ((sumV x : ℝ) + n) / 2 := by
    intro x
    rw [← Finset.mul_sum, Finset.sum_boole]
    have := sumV_eq_pos x
    have h3 : ((sumV x : ℝ) + n) = 2 * (pos x : ℝ) := by exact_mod_cast this
    rw [h3]; unfold pos; simp; ring
  rw [Finset.sum_congr rfl (fun x _ => h2 x), ← Finset.sum_div]
  congr 1
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum0, zero_mul, add_zero]

lemma cf_e0 (p : ℝ) {f μ : Votes n → ℝ} (hfa : Anonymous f) (hfn : Neutral f)
    (hμ : Symmetric μ) (i0 : Fin n) :
    (n : ℝ) * cf p f μ (e0 i0) = p * (1 - p) ^ (n - 1) * ((∑ x, μ x * f x * (sumV x : ℝ)) / 2) := by
  unfold cf
  simp only [condProb_e0]
  have hG : ∀ (σ : Equiv.Perm (Fin n)) x, μ (permV σ x) * f (permV σ x) = μ x * f x :=
    fun σ x => (sym_anon_level hμ hfa x (permV σ x) (sumV_permV σ x).symm).symm
  have := sum_ind_avg (fun x => μ x * f x) hG (sym_neutral_neg hμ hfn) i0
  rw [← this]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => by ring)

lemma majority_mul_sumV (x : Votes n) (hn : Odd n) : majority n x * (sumV x : ℝ) = |(sumV x : ℝ)| := by
  have := sumV_odd hn x
  unfold majority
  split_ifs with h
  · rw [one_mul, abs_of_pos (by exact_mod_cast h)]
  · rw [abs_of_neg (by have : sumV x < 0 := by omega
                       exact_mod_cast this)]; ring

lemma abs_cf_le_abs (hn : Odd n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f μ : Votes n → ℝ} (hfr : IsRule f) (hfa : Anonymous f) (hfn : Neutral f)
    (hμd : IsDistribution μ) (hμ : Symmetric μ) (y : Seen n) :
    |cf p f μ y| ≤ |cf p (majority n) μ y| := by
  refine (abs_cf_le hn hp0 hp1 hfr hfa hfn hμd hμ y).trans ?_
  have : |sampleMajority y| ≤ 1 := by
    unfold sampleMajority; split_ifs <;> norm_num
  calc sampleMajority y * cf p (majority n) μ y
      ≤ |sampleMajority y * cf p (majority n) μ y| := le_abs_self _
    _ = |sampleMajority y| * |cf p (majority n) μ y| := abs_mul _ _
    _ ≤ 1 * |cf p (majority n) μ y| := by gcongr
    _ = _ := one_mul _

theorem theorem1a : Theorem1a := by
  intro n hn hn3 p hp0 hp1 f hfr hfa hfn μ hμd hμ
  have h : ∀ y, |cf p f μ y| ≤ |cf p (majority n) μ y| :=
    abs_cf_le_abs hn hp0.le hp1.le hfr hfa hfn hμd hμ
  refine ⟨_, _, predSet_isGreatest p f μ, predSet_isGreatest p (majority n) μ, ?_, ?_⟩
  · have := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => h y)
    linarith
  · constructor
    · intro heq
      have hA : ∑ y, |cf p f μ y| = ∑ y, |cf p (majority n) μ y| := by linarith
      have hall := (Finset.sum_eq_sum_iff_of_le (fun y _ => h y)).mp hA
      set i0 : Fin n := ⟨0, by omega⟩
      have he := hall (e0 i0) (Finset.mem_univ _)
      have hf := cf_e0 p hfa hfn hμ i0
      have hM := cf_e0 p majority_anonymous (majority_neutral hn) hμ i0
      have hκ : 0 < p * (1 - p) ^ (n - 1) := mul_pos hp0 (pow_pos (by linarith) _)
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      set Sf := ∑ x, μ x * f x * (sumV x : ℝ)
      set SM := ∑ x, μ x * majority n x * (sumV x : ℝ)
      have hSM : SM = ∑ x, μ x * |(sumV x : ℝ)| := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [mul_assoc, majority_mul_sumV x hn]
      have habs : |Sf| = |SM| := by
        have e1 : |p * (1 - p) ^ (n - 1) * (Sf / 2)| = |p * (1 - p) ^ (n - 1) * (SM / 2)| := by
          rw [← hf, ← hM, abs_mul, abs_mul, he]
        rw [abs_mul (p * (1 - p) ^ (n - 1)), abs_mul (p * (1 - p) ^ (n - 1)), abs_of_pos hκ] at e1
        have e2 := mul_left_cancel₀ hκ.ne' e1
        rw [abs_div, abs_div, abs_two] at e2
        linarith
      have hSMnn : 0 ≤ SM := by
        rw [hSM]; exact Finset.sum_nonneg (fun x _ => mul_nonneg (hμd.1 x) (abs_nonneg _))
      rw [abs_of_nonneg hSMnn] at habs
      have term_nn : ∀ (c : ℝ), (c = 1 ∨ c = -1) → ∀ x, 0 ≤ μ x * (|(sumV x : ℝ)| - c * f x * sumV x) := by
        intro c hc x
        refine mul_nonneg (hμd.1 x) ?_
        have h1 : |c * f x * (sumV x : ℝ)| ≤ |(sumV x : ℝ)| := by
          rw [abs_mul, abs_mul]
          have : |c| = 1 := by rcases hc with rfl | rfl <;> simp
          rw [this, one_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (hfr x))
        linarith [le_abs_self (c * f x * (sumV x : ℝ))]
      have key : ∀ c : ℝ, (c = 1 ∨ c = -1) → c * Sf = SM →
          ∀ x, 0 < μ x → c * f x = majority n x := by
        intro c hc hcs x hx
        have hsum : ∑ x, μ x * (|(sumV x : ℝ)| - c * f x * sumV x) = 0 := by
          have : ∑ x, μ x * (|(sumV x : ℝ)| - c * f x * sumV x)
              = SM - c * Sf := by
            rw [hSM, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun x _ => by ring)
          rw [this, hcs, sub_self]
        have hx0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => term_nn c hc x)).mp hsum x
          (Finset.mem_univ x)
        have h2 : |(sumV x : ℝ)| - c * f x * sumV x = 0 := by
          rcases mul_eq_zero.mp hx0 with h | h
          · exact absurd h hx.ne'
          · exact h
        have h3 : (c * f x - majority n x) * (sumV x : ℝ) = 0 := by
          have := majority_mul_sumV x hn
          linarith [this]
        have hs0 : (sumV x : ℝ) ≠ 0 := by exact_mod_cast sumV_odd hn x
        have := (mul_eq_zero.mp h3).resolve_right hs0
        linarith
      by_cases hS : 0 ≤ Sf
      · left
        intro x hx
        have := key 1 (Or.inl rfl) (by rw [one_mul]; rw [abs_of_nonneg hS] at habs; exact habs) x hx
        linarith
      · right
        intro x hx
        have := key (-1) (Or.inr rfl)
          (by rw [abs_of_neg (lt_of_not_ge hS)] at habs; linarith) x hx
        linarith
    · intro hcond
      have hpt : ∀ y, |cf p f μ y| = |cf p (majority n) μ y| := by
        intro y
        rcases hcond with hc | hc
        · congr 1
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rcases (hμd.1 x).lt_or_eq with hx | hx
          · rw [hc x hx]
          · rw [← hx]; ring
        · rw [← abs_neg]
          congr 1
          unfold cf
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rcases (hμd.1 x).lt_or_eq with hx | hx
          · rw [hc x hx]; ring
          · rw [← hx]; ring
      rw [Finset.sum_congr rfl (fun y _ => hpt y)]

/-! ## Part 6. The accuracy of `d*` under `M_n`; a margin of one vote is the hardest case. -/

/-- `E(x) = 𝔼_p[d*(Y) | X = x]`. -/
def Ed (p : ℝ) (x : Votes n) : ℝ := ∑ y, sampleMajority y * condProb p y x

/-- Permuting the seen list. -/
def seenPerm (σ : Equiv.Perm (Fin n)) : Seen n ≃ Seen n where
  toFun y := fun i => y (σ i)
  invFun y := fun i => y (σ.symm i)
  left_inv y := by funext i; simp
  right_inv y := by funext i; simp

lemma sumS_seenPerm (σ : Equiv.Perm (Fin n)) (y : Seen n) : sumS (seenPerm σ y) = sumS y := by
  unfold sumS seenPerm; exact Equiv.sum_comp σ (fun i => ((y i : SignType) : ℤ))

lemma Ed_permV (p : ℝ) (σ : Equiv.Perm (Fin n)) (x : Votes n) : Ed p (permV σ x) = Ed p x := by
  unfold Ed
  symm
  refine Fintype.sum_equiv (seenPerm σ) _ _ (fun y => ?_)
  have h1 : sampleMajority (seenPerm σ y) = sampleMajority y := by
    unfold sampleMajority; rw [sumS_seenPerm]
  have h2 : condProb p (seenPerm σ y) (permV σ x) = condProb p y x := by
    unfold condProb seenPerm permV
    exact Equiv.prod_comp σ (fun i => seeProb p (x.1 i) (y i))
  rw [h1, h2]

/-- Negating the seen list. -/
def seenNeg (n : ℕ) : Seen n ≃ Seen n where
  toFun y := fun i => -y i
  invFun y := fun i => -y i
  left_inv y := by funext i; simp
  right_inv y := by funext i; simp

lemma Ed_negV (p : ℝ) (x : Votes n) : Ed p (negV x) = -Ed p x := by
  unfold Ed
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (seenNeg n) _ _ (fun y => ?_)
  have h1 : sampleMajority (seenNeg n y) = -sampleMajority y := by
    have : sumS (seenNeg n y) = -sumS y := by simp [sumS, seenNeg, Finset.sum_neg_distrib]
    unfold sampleMajority; rw [this]
    rcases lt_trichotomy 0 (sumS y) with h | h | h
    · rw [if_neg (by omega), if_neg (by omega), if_pos h]
    · rw [← h]; simp
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]; ring
  have h2 : condProb p (seenNeg n y) x = condProb p y (negV x) := by
    unfold condProb seenNeg negV
    refine Finset.prod_congr rfl (fun i _ => ?_)
    show seeProb p (x.1 i) (-y i) = seeProb p (-x.1 i) (y i)
    rw [seeProb_neg]
  rw [h1, h2]; ring

lemma sampleMajority_mono {y y' : Seen n} (h : sumS y ≤ sumS y') :
    sampleMajority y ≤ sampleMajority y' := by
  unfold sampleMajority
  split_ifs <;> (try norm_num) <;> omega

lemma sumS_update (y : Seen n) (j : Fin n) (b : SignType) :
    sumS (Function.update y j b) = sumS y - (y j : ℤ) + (b : ℤ) := by
  unfold sumS
  have : ∀ i, ((Function.update y j b i : SignType) : ℤ)
      = Function.update (fun i => ((y i : SignType) : ℤ)) j (b : ℤ) i := by
    intro i; by_cases h : i = j
    · subst h; simp
    · simp [Function.update_of_ne h]
  simp only [this]
  rw [Finset.sum_update_of_mem (Finset.mem_univ j),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j) (fun i => ((y i : SignType) : ℤ))]
  ring

/-- Flip the vote of `j` to `a`. -/
def setV (x : Votes n) (j : Fin n) (a : SignType) (ha : a ≠ 0) : Votes n :=
  ⟨Function.update x.1 j a, fun i => by
    by_cases h : i = j
    · subst h; simpa using ha
    · rw [Function.update_of_ne h]; exact x.2 i⟩

lemma condProb_update (p : ℝ) (x : Votes n) (j : Fin n) (a : SignType) (ha : a ≠ 0)
    (y : Seen n) (b : SignType) :
    condProb p (Function.update y j b) (setV x j a ha)
      = seeProb p a b * ∏ i ∈ Finset.univ \ {j}, seeProb p (x.1 i) (y i) := by
  unfold condProb setV
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have : i ≠ j := by simpa using hi
  simp [Function.update_of_ne this]

lemma condProb_split (p : ℝ) (x : Votes n) (j : Fin n) (y : Seen n) :
    condProb p y x = seeProb p (x.1 j) (y j) * ∏ i ∈ Finset.univ \ {j}, seeProb p (x.1 i) (y i) := by
  unfold condProb
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j)]

/-- Turning a vote `-1` into `1` does not lower `E`. -/
lemma Ed_flip_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Votes n) (j : Fin n)
    (hj : x.1 j = -1) : Ed p x ≤ Ed p (setV x j 1 one_ne_zero) := by
  unfold Ed
  -- reindex the right side by y ↦ update y j (-y j)
  let τ : Seen n ≃ Seen n :=
    { toFun := fun y => Function.update y j (-y j)
      invFun := fun y => Function.update y j (-y j)
      left_inv := fun y => by funext i; by_cases h : i = j <;> simp [h]
      right_inv := fun y => by funext i; by_cases h : i = j <;> simp [h] }
  rw [show ∑ y, sampleMajority y * condProb p y (setV x j 1 one_ne_zero)
      = ∑ y, sampleMajority (τ y) * condProb p (τ y) (setV x j 1 one_ne_zero) from
      (Fintype.sum_equiv τ (fun y => sampleMajority (τ y) * condProb p (τ y) (setV x j 1 one_ne_zero))
        (fun y => sampleMajority y * condProb p y (setV x j 1 one_ne_zero)) (fun y => rfl)).symm]
  refine Finset.sum_le_sum (fun y _ => ?_)
  have hP : condProb p (τ y) (setV x j 1 one_ne_zero) = condProb p y x := by
    show condProb p (Function.update y j (-y j)) (setV x j 1 one_ne_zero) = _
    rw [condProb_update, condProb_split p x j y, hj]
    congr 1
    rw [← seeProb_neg]
  rw [hP]
  have hnn : 0 ≤ condProb p y x := by
    unfold condProb
    exact Finset.prod_nonneg (fun i _ => by unfold seeProb; split_ifs <;> linarith)
  by_cases hy : y j = 1
  · have : condProb p y x = 0 := by
      rw [condProb_split p x j y, hj, hy]; simp [seeProb]
    rw [this]; simp
  · refine mul_le_mul_of_nonneg_right (sampleMajority_mono ?_) hnn
    show sumS y ≤ sumS (Function.update y j (-y j))
    rw [sumS_update]
    rcases (show y j = 0 ∨ y j = 1 ∨ y j = -1 by rcases y j with _ | _ | _ <;> simp) with h | h | h
    · rw [h]; simp
    · exact absurd h hy
    · rw [h]; simp only [SignType.coe_neg, SignType.coe_one, neg_neg]; omega

lemma sumV_setV (x : Votes n) (j : Fin n) (a : SignType) (ha : a ≠ 0) :
    sumV (setV x j a ha) = sumV x - (x.1 j : ℤ) + (a : ℤ) := by
  have := sumS_update x.1 j a
  exact this

lemma setV_setV (x : Votes n) (j : Fin n) (hj : x.1 j = 1) :
    setV (setV x j (-1) (by decide)) j 1 one_ne_zero = x := by
  apply Subtype.ext; funext i
  by_cases h : i = j
  · subst h; simp [setV, hj]
  · simp [setV, Function.update_of_ne h]

lemma sumV_odd' (hn : Odd n) (x : Votes n) : Odd (sumV x) := by
  have := sumV_eq_pos x
  obtain ⟨k, hk⟩ := hn
  have h3 : (n : ℤ) = 2 * k + 1 := by exact_mod_cast hk
  exact ⟨(pos x : ℤ) - k - 1, by omega⟩

/-- Margin one is the hardest case: `E(x1) ≤ E(x)` whenever `s(x) > 0` and `s(x1) = 1`. -/
lemma Ed_margin_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x1 : Votes n) (h1 : sumV x1 = 1) :
    ∀ k : ℕ, ∀ x : Votes n, sumV x = 2 * k + 1 → Ed p x1 ≤ Ed p x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    obtain ⟨σ, rfl⟩ := exists_perm_of_sumV_eq x1 x (by rw [h1, hx]; simp)
    rw [Ed_permV]
  | succ k ih =>
    intro x hx
    obtain ⟨j, hj⟩ : ∃ j, x.1 j = 1 := by
      by_contra hne
      push_neg at hne
      have hall : ∀ i, x.1 i = -1 := fun i => (vote_cases x i).resolve_left (hne i)
      have : sumV x = -(n : ℤ) := by
        unfold sumV; simp [hall]
      omega
    have hx'' : sumV (setV x j (-1) (by decide)) = 2 * k + 1 := by
      rw [sumV_setV, hj, hx]; simp; ring
    have := Ed_flip_le hp0 hp1 (setV x j (-1) (by decide)) j (by simp [setV])
    rw [setV_setV x j hj] at this
    exact (ih _ hx'').trans this

lemma exists_sumV_one (hn : Odd n) : ∃ x1 : Votes n, sumV x1 = 1 := by
  obtain ⟨k, hk⟩ := hn
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := k + 1) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  let x1 : Votes n := ⟨fun i => if i ∈ S then 1 else -1, fun i => by dsimp only; split_ifs <;> decide⟩
  refine ⟨x1, ?_⟩
  have h := sumV_eq_pos x1
  have hp : pos x1 = k + 1 := by
    unfold pos
    have : Finset.univ.filter (fun i => x1.1 i = 1) = S := by
      ext i; by_cases hi : i ∈ S <;> simp [x1, hi]
    rw [this, hS]
  rw [hp] at h
  have h3 : (n : ℤ) = 2 * k + 1 := by exact_mod_cast hk
  push_cast at h; omega

/-- `M_n(x) E(x) ≥ E(x1)` for all `x`, with equality at margin one. -/
lemma majority_Ed_ge (hn : Odd n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x1 : Votes n)
    (h1 : sumV x1 = 1) (x : Votes n) : Ed p x1 ≤ majority n x * Ed p x := by
  have hodd : ∀ z : Votes n, 0 < sumV z → ∃ k : ℕ, sumV z = 2 * k + 1 := by
    intro z hz
    obtain ⟨m, hm⟩ := sumV_odd' hn z
    exact ⟨m.toNat, by omega⟩
  unfold majority
  by_cases h : 0 < sumV x
  · rw [if_pos h, one_mul]
    obtain ⟨k, hk⟩ := hodd x h
    exact Ed_margin_one hp0 hp1 x1 h1 k x hk
  · rw [if_neg h]
    have hneg : 0 < sumV (negV x) := by rw [sumV_negV]; have := sumV_odd hn x; omega
    obtain ⟨k, hk⟩ := hodd _ hneg
    have := Ed_margin_one hp0 hp1 x1 h1 k _ hk
    rw [Ed_negV] at this; linarith

lemma majority_Ed_one {p : ℝ} (x1 : Votes n) (h1 : sumV x1 = 1) (x : Votes n)
    (hx : |sumV x| = 1) : majority n x * Ed p x = Ed p x1 := by
  unfold majority
  rcases abs_cases (sumV x) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [hx] at h
    rw [if_pos (by omega), one_mul]
    obtain ⟨σ, rfl⟩ := exists_perm_of_sumV_eq x1 x (by rw [h1]; omega)
    rw [Ed_permV]
  · rw [if_neg (by omega)]
    obtain ⟨σ, hσ⟩ := exists_perm_of_sumV_eq x1 (negV x) (by rw [h1, sumV_negV]; omega)
    have := Ed_negV p x
    rw [hσ, Ed_permV] at this
    linarith

/-! ## Part 7. Theorem 1(b) and the optimality of `d*`. -/

lemma expAcc_avg {p : ℝ} {f μ : Votes n → ℝ} (hμd : IsDistribution μ) (d : Seen n → ℝ) :
    expectedAccuracy p f μ d = ∑ x, μ x * accuracy p f d x := by
  unfold expectedAccuracy accuracy
  have : ∑ x, μ x * ((1 + f x * ∑ y, d y * condProb p y x) / 2)
      = (∑ x, μ x + ∑ x, ∑ y, μ x * f x * d y * condProb p y x) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    have : ∑ i, μ x * f x * d i * condProb p i x = μ x * ∑ i, f x * (d i * condProb p i x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [this]; ring
  rw [this, hμd.2]

lemma dstar_cf (hn : Odd n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {μ : Votes n → ℝ}
    (hμd : IsDistribution μ) (hμ : Symmetric μ) (y : Seen n) :
    sampleMajority y * cf p (majority n) μ y = |cf p (majority n) μ y| := by
  have h1 := abs_cf_le hn hp0 hp1 majority_isRule majority_anonymous (majority_neutral hn) hμd hμ y
  have : |sampleMajority y| ≤ 1 := by unfold sampleMajority; split_ifs <;> norm_num
  have h2 : sampleMajority y * cf p (majority n) μ y ≤ |cf p (majority n) μ y| := by
    calc _ ≤ |sampleMajority y * cf p (majority n) μ y| := le_abs_self _
      _ = |sampleMajority y| * |cf p (majority n) μ y| := abs_mul _ _
      _ ≤ 1 * |cf p (majority n) μ y| := by gcongr
      _ = _ := one_mul _
  linarith

lemma dstar_expAcc (hn : Odd n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {μ : Votes n → ℝ}
    (hμd : IsDistribution μ) (hμ : Symmetric μ) :
    expectedAccuracy p (majority n) μ sampleMajority = (1 + ∑ y, |cf p (majority n) μ y|) / 2 := by
  rw [expAcc_eq]
  congr 2
  exact Finset.sum_congr rfl (fun y _ => dstar_cf hn hp0 hp1 hμd hμ y)

lemma sampleMajority_isForecast : IsForecast (sampleMajority (n := n)) := by
  intro y; unfold sampleMajority; split_ifs <;> norm_num

/-- The uniform distribution on the lists with margin one. -/
def mu1 (n : ℕ) (x : Votes n) : ℝ :=
  if |sumV x| = 1 then 1 / ((Finset.univ.filter (fun z : Votes n => |sumV z| = 1)).card : ℝ) else 0

lemma mu1_dist (hn : Odd n) : IsDistribution (mu1 n) := by
  obtain ⟨x1, h1⟩ := exists_sumV_one hn
  have hpos : (0 : ℝ) < ((Finset.univ.filter (fun z : Votes n => |sumV z| = 1)).card : ℝ) := by
    have : x1 ∈ Finset.univ.filter (fun z : Votes n => |sumV z| = 1) := by simp [h1]
    exact_mod_cast Finset.card_pos.mpr ⟨x1, this⟩
  constructor
  · intro x; unfold mu1; split_ifs <;> positivity
  · unfold mu1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    field_simp

lemma mu1_sym : Symmetric (mu1 n) := by
  constructor
  · intro σ x; unfold mu1; rw [sumV_permV]
  · intro x; unfold mu1; rw [sumV_negV, abs_neg]

/-- The value `V_p(M_n)`, attained by `d*`. -/
lemma guar_majority (hn : Odd n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x1 : Votes n)
    (h1 : sumV x1 = 1) :
    IsLeast (Set.range (accuracy p (majority n) sampleMajority)) ((1 + Ed p x1) / 2) ∧
    (1 + ∑ y, |cf p (majority n) (mu1 n) y|) / 2 = (1 + Ed p x1) / 2 := by
  have hacc : ∀ x, accuracy p (majority n) sampleMajority x = (1 + majority n x * Ed p x) / 2 :=
    fun x => rfl
  refine ⟨⟨⟨x1, ?_⟩, ?_⟩, ?_⟩
  · rw [hacc]; unfold majority; rw [if_pos (by omega), one_mul]
  · rintro v ⟨x, rfl⟩
    rw [hacc]; linarith [majority_Ed_ge hn hp0 hp1 x1 h1 x]
  · rw [← dstar_expAcc hn hp0 hp1 (mu1_dist hn) mu1_sym, expAcc_avg (mu1_dist hn)]
    have : ∀ x, mu1 n x * accuracy p (majority n) sampleMajority x = mu1 n x * ((1 + Ed p x1) / 2) := by
      intro x
      unfold mu1
      split_ifs with hx
      · rw [hacc, majority_Ed_one x1 h1 x hx]
      · simp
    rw [Finset.sum_congr rfl (fun x _ => this x), ← Finset.sum_mul, (mu1_dist hn).2, one_mul]

/-- Every guaranteed accuracy of an anonymous neutral rule is at most `½ + ½ Σ_y |c_{M_n}(y)|`
under `mu1` (Steps (3) and Theorem 1(a)). -/
lemma guar_le (hn : Odd n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : Votes n → ℝ}
    (hfr : IsRule f) (hfa : Anonymous f) (hfn : Neutral f) :
    ∀ v ∈ guarSet p f, v ≤ (1 + ∑ y, |cf p (majority n) (mu1 n) y|) / 2 := by
  rintro v ⟨d, hd, hv⟩
  have h1 : v ≤ expectedAccuracy p f (mu1 n) d := by
    rw [expAcc_avg (mu1_dist hn)]
    calc v = ∑ x, mu1 n x * v := by rw [← Finset.sum_mul, (mu1_dist hn).2, one_mul]
      _ ≤ ∑ x, mu1 n x * accuracy p f d x := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          exact mul_le_mul_of_nonneg_left (hv.2 ⟨x, rfl⟩) ((mu1_dist hn).1 x)
  have h2 := (predSet_isGreatest p f (mu1 n)).2 ⟨d, hd, rfl⟩
  have h3 : ∑ y, |cf p f (mu1 n) y| ≤ ∑ y, |cf p (majority n) (mu1 n) y| :=
    Finset.sum_le_sum (fun y _ => abs_cf_le_abs hn hp0 hp1 hfr hfa hfn (mu1_dist hn) mu1_sym y)
  linarith

/-- The max-min value exists for every rule (compactness of the set of forecasts). -/
lemma guarSet_exists (p : ℝ) (f : Votes n → ℝ) : ∃ v, IsGreatest (guarSet p f) v := by
  have hne : (Finset.univ : Finset (Votes n)).Nonempty := ⟨allOnes n, Finset.mem_univ _⟩
  let g : (Seen n → ℝ) → ℝ := fun d => Finset.univ.inf' hne (fun x => accuracy p f d x)
  have hcont : Continuous g := by
    refine Continuous.finset_inf'_apply hne (fun x _ => ?_)
    unfold accuracy
    fun_prop
  let B : Set (Seen n → ℝ) := Set.univ.pi (fun _ => Set.Icc (-1) 1)
  have hB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hBne : B.Nonempty := ⟨fun _ => 0, fun y _ => by simp⟩
  obtain ⟨d0, hd0, hmax⟩ := hB.exists_isMaxOn hBne hcont.continuousOn
  have hleast : ∀ d, IsLeast (Set.range (accuracy p f d)) (g d) := by
    intro d
    refine ⟨?_, ?_⟩
    · obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_inf' hne (fun x => accuracy p f d x)
      exact ⟨x, hx.symm⟩
    · rintro v ⟨x, rfl⟩
      exact Finset.inf'_le _ (Finset.mem_univ x)
  refine ⟨g d0, ⟨d0, fun y => by simpa [B] using hd0 y (Set.mem_univ y), hleast d0⟩, ?_⟩
  rintro v ⟨d, hd, hv⟩
  rw [hv.unique (hleast d)]
  exact hmax (show d ∈ B from fun y _ => by simpa using hd y)

theorem theorem1_dstar : Theorem1_dstar := by
  intro n hn hn3 p hp0 hp1
  obtain ⟨x1, h1⟩ := exists_sumV_one hn
  obtain ⟨hl, heq⟩ := guar_majority hn hp0.le hp1.le x1 h1
  refine ⟨sampleMajority_isForecast, ?_, ⟨(1 + Ed p x1) / 2, ⟨⟨_, sampleMajority_isForecast, hl⟩, ?_⟩, hl⟩⟩
  · intro μ hμd hμ
    rw [dstar_expAcc hn hp0.le hp1.le hμd hμ]
    exact predSet_isGreatest p (majority n) μ
  · intro v hv
    rw [← heq]
    exact guar_le hn hp0.le hp1.le majority_isRule majority_anonymous (majority_neutral hn) v hv

theorem theorem1b : Theorem1b := by
  intro n hn hn3 p hp0 hp1 f hfr hfa hfn
  obtain ⟨x1, h1⟩ := exists_sumV_one hn
  obtain ⟨hl, heq⟩ := guar_majority hn hp0.le hp1.le x1 h1
  obtain ⟨v, hv⟩ := guarSet_exists p f
  refine ⟨v, (1 + Ed p x1) / 2, hv, ⟨⟨_, sampleMajority_isForecast, hl⟩, ?_⟩, ?_⟩
  · intro u hu
    rw [← heq]
    exact guar_le hn hp0.le hp1.le majority_isRule majority_anonymous (majority_neutral hn) u hu
  · rw [← heq]
    exact guar_le hn hp0.le hp1.le hfr hfa hfn v hv.1

/-! ## Sanity checks: the hypotheses can be met. -/

/-- The independent fair distribution `μ_n` (uniform) is a symmetric distribution. -/
lemma uniform_dist_sym : IsDistribution (fun _ : Votes n => 1 / (Fintype.card (Votes n) : ℝ)) ∧
    Symmetric (fun _ : Votes n => 1 / (Fintype.card (Votes n) : ℝ)) := by
  have hpos : (0 : ℝ) < Fintype.card (Votes n) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨allOnes n⟩
  refine ⟨⟨fun _ => by positivity, ?_⟩, ⟨fun _ _ => rfl, fun _ => rfl⟩⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- `M_n` is an anonymous and neutral rule for odd `n`. -/
lemma majority_ok (hn : Odd n) :
    IsRule (majority n) ∧ Anonymous (majority n) ∧ Neutral (majority n) :=
  ⟨majority_isRule, majority_anonymous, majority_neutral hn⟩

end

end Paper
