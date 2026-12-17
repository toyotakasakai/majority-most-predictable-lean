import Paper.Statements
import Paper.Proofs
import Paper.Theorem2
import Paper.Prop2Comp

/-! # Proposition 2 (Representative democracy).
Finite sums over `{-1,1}^9` and `{-1,0,1}^9` are evaluated by the kernel on the integer mirrors
of `Paper.Prop2Comp` (`decide +kernel`, no `native_decide`). -/

namespace Paper

open Finset

noncomputable section

variable {n : ℕ}

/-- Integer weight of seeing `b` when the vote is `a`. -/
def Wz (pn pd : ℤ) (a b : SignType) : ℤ := if b = a then pn else if b = 0 then pd - pn else 0
def wtZ (pn pd : ℤ) (a b : SignType) : ℤ := if a = 0 then 0 else Wz pn pd a b

lemma ofFn_cons' {m : ℕ} (a : SignType) (x : Fin m → SignType) :
    List.ofFn (Fin.cons a x : Fin (m+1) → SignType) = a :: List.ofFn x := by
  simp [List.ofFn_succ]

lemma sumL_eq : ∀ (n : ℕ) (F : SL → ℤ), ∑ y : Fin n → SignType, F (List.ofFn y) = sumL n F
  | 0, F => by simp [sumL]
  | n + 1, F => by
    rw [sum_fin_succ_fun, sum_signType]
    simp only [ofFn_cons']
    have h := fun a : SignType => sumL_eq n (fun l => F (a :: l))
    rw [h 0, h (-1), h 1]
    rfl

lemma cs_eq (pn pd : ℤ) : ∀ (n : ℕ) (G : SL → ℤ) (y : Fin n → SignType),
    ∑ x : Fin n → SignType, G (List.ofFn x) * ∏ i, wtZ pn pd (x i) (y i) = cs pn pd G (List.ofFn y)
  | 0, G, y => by simp [cs]
  | n + 1, G, y => by
    rw [sum_fin_succ_fun, sum_signType]
    have hy : List.ofFn y = y 0 :: List.ofFn (fun i : Fin n => y i.succ) := List.ofFn_succ (f := y)
    have key : ∀ a : SignType, ∑ x' : Fin n → SignType,
        G (List.ofFn (Fin.cons a x' : Fin (n+1) → SignType)) *
          ∏ i, wtZ pn pd ((Fin.cons a x' : Fin (n+1) → SignType) i) (y i)
        = wtZ pn pd a (y 0) * cs pn pd (fun l => G (a :: l)) (List.ofFn (fun i : Fin n => y i.succ)) := by
      intro a
      rw [← cs_eq pn pd n (fun l => G (a :: l)), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x' _ => ?_)
      rw [ofFn_cons', Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    rw [key, key, key, hy]
    rcases h : y 0 <;> simp [cs, wtZ, Wz] <;> ring

lemma cy_eq (pn pd : ℤ) : ∀ (n : ℕ) (D : SL → ℤ) (x : Fin n → SignType), (∀ i, x i ≠ 0) →
    ∑ y : Fin n → SignType, D (List.ofFn y) * ∏ i, Wz pn pd (x i) (y i) = cy pn pd D (List.ofFn x)
  | 0, D, x, _ => by simp [cy]
  | n + 1, D, x, hx => by
    rw [sum_fin_succ_fun, sum_signType]
    have hxl : List.ofFn x = x 0 :: List.ofFn (fun i : Fin n => x i.succ) := List.ofFn_succ (f := x)
    have key : ∀ b : SignType, ∑ y' : Fin n → SignType,
        D (List.ofFn (Fin.cons b y' : Fin (n+1) → SignType)) *
          ∏ i, Wz pn pd (x i) ((Fin.cons b y' : Fin (n+1) → SignType) i)
        = Wz pn pd (x 0) b * cy pn pd (fun l => D (b :: l)) (List.ofFn (fun i : Fin n => x i.succ)) := by
      intro b
      rw [← cy_eq pn pd n (fun l => D (b :: l)) _ (fun i => hx i.succ), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y' _ => ?_)
      rw [ofFn_cons', Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    rw [key, key, key, hxl]
    have h0 := hx 0
    rcases h : x 0 <;> simp_all [cy, Wz] <;> ring

lemma allV_spec : ∀ (n : ℕ) (P : SL → Bool), allV n P = true →
    ∀ x : Fin n → SignType, (∀ i, x i ≠ 0) → P (List.ofFn x) = true
  | 0, P, h, x, _ => by simpa [allV] using h
  | n + 1, P, h, x, hx => by
    simp only [allV, Bool.and_eq_true] at h
    rw [List.ofFn_succ]
    have h0 := hx 0
    rcases hx0 : x 0 with _ | _ | _
    · exact absurd hx0 h0
    · exact allV_spec n _ h.1 (fun i => x i.succ) (fun i => hx i.succ)
    · exact allV_spec n _ h.2 (fun i => x i.succ) (fun i => hx i.succ)

lemma seeProb_div (pn pd : ℤ) (hpd : (pd : ℝ) ≠ 0) (a b : SignType) :
    seeProb ((pn : ℝ) / pd) a b = (Wz pn pd a b : ℝ) / pd := by
  unfold seeProb Wz
  split_ifs <;> push_cast <;> field_simp <;> ring_nf

lemma condProb_div (pn pd : ℤ) (hpd : (pd : ℝ) ≠ 0) (y : Seen n) (x : Votes n) :
    condProb ((pn : ℝ) / pd) y x = (∏ i, (Wz pn pd (x.1 i) (y i) : ℝ)) / (pd : ℝ) ^ n := by
  unfold condProb
  simp_rw [seeProb_div pn pd hpd]
  rw [Finset.prod_div_distrib (s := (Finset.univ : Finset (Fin n))), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Sum over votes of `G(x) P(y | x)`, by the integer mirror `cs`. -/
lemma votes_cs (pn pd : ℤ) (hpd : (pd : ℝ) ≠ 0) (G : SL → ℤ) (y : Seen n) :
    ∑ x : Votes n, (G (List.ofFn x.1) : ℝ) * condProb ((pn : ℝ) / pd) y x
      = (cs pn pd G (List.ofFn y) : ℝ) / (pd : ℝ) ^ n := by
  rw [← cs_eq pn pd n G y]
  push_cast
  rw [Finset.sum_div]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : Fin n → SignType => ∀ i, x i ≠ 0)
    (fun x => (G (List.ofFn x) : ℝ) * (∏ i, (wtZ pn pd (x i) (y i) : ℝ)) / (pd : ℝ) ^ n)]
  have h2 : ∑ x : {x : Fin n → SignType // ¬ ∀ i, x i ≠ 0},
      (G (List.ofFn x.1) : ℝ) * (∏ i, (wtZ pn pd (x.1 i) (y i) : ℝ)) / (pd : ℝ) ^ n = 0 := by
    refine Finset.sum_eq_zero (fun x _ => ?_)
    obtain ⟨i, hi⟩ : ∃ i, x.1 i = 0 := by simpa using x.2
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [wtZ, hi])]
    simp
  rw [h2, add_zero]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [condProb_div pn pd hpd, mul_div_assoc]
  have hw : ∏ i, (wtZ pn pd (x.1 i) (y i) : ℝ) = ∏ i, (Wz pn pd (x.1 i) (y i) : ℝ) :=
    Finset.prod_congr rfl (fun i _ => by simp [wtZ, x.2 i])
  rw [hw]

/-- `E_p[d(Y) | X = x]` by the integer mirror `cy`. -/
lemma seen_cy (pn pd : ℤ) (hpd : (pd : ℝ) ≠ 0) (D : SL → ℤ) (x : Votes n) :
    ∑ y : Seen n, (D (List.ofFn y) : ℝ) * condProb ((pn : ℝ) / pd) y x
      = (cy pn pd D (List.ofFn x.1) : ℝ) / (pd : ℝ) ^ n := by
  rw [← cy_eq pn pd n D x.1 x.2]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [condProb_div pn pd hpd, mul_div_assoc]

lemma maj3_cast (a b c : ℤ) : maj3 (a : ℝ) b c = ((m3Z a b c : ℤ) : ℝ) := by
  unfold maj3 m3Z
  have : (0 : ℝ) < (a : ℝ) + b + c ↔ 0 < a + b + c := by
    constructor <;> intro h <;> exact_mod_cast h
  split_ifs with h1 h2 h2 <;> simp_all

lemma sign_cast (s : SignType) : ((s : SignType) : ℝ) = (((s : ℤ)) : ℝ) := by
  rcases s with _ | _ | _ <;> simp

lemma repDemocracy_eq (x : Votes 9) : repDemocracy x = (repL (List.ofFn x.1) : ℝ) := by
  simp only [repDemocracy, List.ofFn_succ, List.ofFn_zero, sign_cast, maj3_cast]
  rfl

/-- `V_p(f) ≤ V_p(f, μ)`, formula (3), for any distribution `μ`. -/
lemma guar_le_mu {p : ℝ} {f μ : Votes n → ℝ} (hμ : IsDistribution μ) :
    ∀ v ∈ guarSet p f, v ≤ (1 + ∑ y, |cf p f μ y|) / 2 := by
  rintro v ⟨d, hd, hv⟩
  have h1 : v ≤ expectedAccuracy p f μ d := by
    rw [expAcc_avg hμ]
    calc v = ∑ x, μ x * v := by rw [← Finset.sum_mul, hμ.2, one_mul]
      _ ≤ ∑ x, μ x * accuracy p f d x := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          exact mul_le_mul_of_nonneg_left (hv.2 ⟨x, rfl⟩) (hμ.1 x)
  have h2 := (predSet_isGreatest p f μ).2 ⟨d, hd, rfl⟩
  linarith

/-! ## Kernel computations. -/

theorem comp_mu1 : cs 0 1 mu1Z (List.ofFn (fun _ : Fin 9 => (0 : SignType))) = 162 := by
  decide +kernel
theorem comp_mu2 : cs 0 1 mu2Z (List.ofFn (fun _ : Fin 9 => (0 : SignType))) = 216 := by
  decide +kernel
theorem comp_S1 : sumL 9 (fun l => |cs 9 10 (fun l => mu1Z l * repL l) l|) = 112984174350 := by
  decide +kernel
theorem comp_S2 : sumL 9 (fun l => |cs 1 2 (fun l => mu2Z l * repL l) l|) = 26352 := by
  decide +kernel
theorem comp_att : allV 9 (fun l => decide (697433175 ≤ repL l * cy 9 10 dL l)) = true := by
  decide +kernel
theorem comp_eq : repL [-1, -1, 1, -1, -1, 1, -1, 1, 1] * cy 9 10 dL [-1, -1, 1, -1, -1, 1, -1, 1, 1]
    = 697433175 := by
  decide +kernel


/-! ## Assembling Proposition 2. -/

lemma dL_bounds (l : SL) : -1 ≤ dL l ∧ dL l ≤ 1 := by
  unfold dL
  have := Nat.mod_lt (dNat / 3 ^ idxL l) (by norm_num : 3 > 0)
  omega

lemma condProb_zero_one (x : Votes n) :
    condProb (((0 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)) (fun _ => (0 : SignType)) x = 1 := by
  unfold condProb
  refine Finset.prod_eq_one (fun i _ => ?_)
  have := x.2 i
  unfold seeProb
  rw [if_neg (Ne.symm this)]
  simp

lemma isDist_of (M : SL → ℤ) (c : ℝ) (hc : 0 < c) (hM : ∀ l, M l = 0 ∨ M l = 1)
    (hsum : cs 0 1 M (List.ofFn (fun _ : Fin n => (0 : SignType))) = c) :
    IsDistribution (fun x : Votes n => (M (List.ofFn x.1) : ℝ) / c) := by
  refine ⟨fun x => ?_, ?_⟩
  · show 0 ≤ (M (List.ofFn x.1) : ℝ) / c
    rcases hM (List.ofFn x.1) with h | h <;> rw [h] <;> positivity
  · have := votes_cs (n := n) 0 1 (by norm_num) M (fun _ => 0)
    simp only [condProb_zero_one, mul_one] at this
    rw [← Finset.sum_div, this]
    simp only [Int.cast_one, one_pow, div_one]
    rw [hsum]; exact div_self hc.ne'

lemma sum_abs_cf (pn pd : ℤ) (hpd : (0 : ℝ) < pd) (c : ℝ) (hc : 0 < c) (M Fz : SL → ℤ)
    (f : Votes n → ℝ) (hf : ∀ x, f x = (Fz (List.ofFn x.1) : ℝ)) :
    ∑ y, |cf ((pn : ℝ) / pd) f (fun x => (M (List.ofFn x.1) : ℝ) / c) y|
      = (sumL n (fun l => |cs pn pd (fun l => M l * Fz l) l|) : ℝ) / (c * (pd : ℝ) ^ n) := by
  have hcf : ∀ y, cf ((pn : ℝ) / pd) f (fun x => (M (List.ofFn x.1) : ℝ) / c) y
      = (cs pn pd (fun l => M l * Fz l) (List.ofFn y) : ℝ) / (c * (pd : ℝ) ^ n) := by
    intro y
    unfold cf
    have e : ∑ x : Votes n, (M (List.ofFn x.1) : ℝ) / c * f x * condProb ((pn : ℝ) / pd) y x
        = (1 / c) * ∑ x : Votes n, (((fun l => M l * Fz l) (List.ofFn x.1) : ℤ) : ℝ)
            * condProb ((pn : ℝ) / pd) y x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [hf x]; push_cast; ring
    rw [e, votes_cs pn pd hpd.ne' (fun l => M l * Fz l) y]
    field_simp
  simp_rw [hcf, abs_div, abs_of_pos (by positivity : (0 : ℝ) < c * (pd : ℝ) ^ n)]
  rw [← Finset.sum_div, ← sumL_eq]
  push_cast
  rfl

def xStar : Votes 9 := ⟨![-1, -1, 1, -1, -1, 1, -1, 1, 1], by decide⟩

lemma ofFn_xStar : List.ofFn xStar.1 = [-1, -1, 1, -1, -1, 1, -1, 1, 1] := by decide

theorem proposition2 : Proposition2 := by
  have e9 : (9 / 10 : ℝ) = ((9 : ℤ) : ℝ) / ((10 : ℤ) : ℝ) := by norm_num
  have e2 : (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) := by norm_num
  have hM1 : ∀ l, mu1Z l = 0 ∨ mu1Z l = 1 := fun l => by unfold mu1Z; split_ifs <;> simp
  have hM2 : ∀ l, mu2Z l = 0 ∨ mu2Z l = 1 := fun l => by unfold mu2Z; split_ifs <;> simp
  have hd1 := isDist_of (n := 9) mu1Z 162 (by norm_num) hM1 (by rw [comp_mu1]; norm_num)
  have hd2 := isDist_of (n := 9) mu2Z 216 (by norm_num) hM2 (by rw [comp_mu2]; norm_num)
  have hmaj := theorem2a
  refine ⟨⟨?_, ?_, by norm_num⟩, ⟨?_, ?_⟩⟩
  · -- V_{0.9}(f)
    rw [e9]
    let d : Seen 9 → ℝ := fun y => (dL (List.ofFn y) : ℝ)
    have hacc : ∀ x : Votes 9, accuracy (((9 : ℤ) : ℝ) / ((10 : ℤ) : ℝ)) repDemocracy d x
        = (1 + ((repL (List.ofFn x.1) * cy 9 10 dL (List.ofFn x.1) : ℤ) : ℝ) / 10 ^ 9) / 2 := by
      intro x
      unfold accuracy
      rw [repDemocracy_eq, seen_cy 9 10 (by norm_num) dL x]
      push_cast; ring
    refine ⟨⟨d, fun y => ?_, ⟨xStar, ?_⟩, ?_⟩, ?_⟩
    · have h1 : (-1 : ℤ) ≤ dL (List.ofFn y) := (dL_bounds (List.ofFn y)).1
      have h2 : dL (List.ofFn y) ≤ 1 := (dL_bounds (List.ofFn y)).2
      show (-1 : ℝ) ≤ ((dL (List.ofFn y) : ℤ) : ℝ) ∧ ((dL (List.ofFn y) : ℤ) : ℝ) ≤ 1
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · rw [hacc, ofFn_xStar, comp_eq]; norm_num
    · rintro _ ⟨x, rfl⟩
      rw [hacc]
      have h := allV_spec 9 _ comp_att x.1 x.2
      have h' : (697433175 : ℝ) ≤ ((repL (List.ofFn x.1) * cy 9 10 dL (List.ofFn x.1) : ℤ) : ℝ) := by
        exact_mod_cast of_decide_eq_true h
      have : (67897327 / 80000000 : ℝ) = (1 + 697433175 / 10 ^ 9) / 2 := by norm_num
      rw [this]
      gcongr
    · intro v hv
      have h := guar_le_mu hd1 v hv
      rw [sum_abs_cf 9 10 (by norm_num) 162 (by norm_num) mu1Z repL repDemocracy repDemocracy_eq,
        comp_S1] at h
      norm_num at h ⊢
      linarith
  · -- V_{0.9}(M_9)
    have h := (hmaj (9 / 10) (by norm_num) (by norm_num) 9 (by decide) (by norm_num)).1
    have hv : (1 / 2 + 9 / 10 / 2 * probDiff01 ((9 - 1) / 2) (9 / 10) : ℝ) = 825592343 / 1000000000 := by
      norm_num [probDiff01, binomPMF, Finset.sum_range_succ, Nat.choose]
    rwa [hv] at h
  · -- V_{0.5}(f) ≤ 317/512
    obtain ⟨v, hv⟩ := guarSet_exists (1 / 2 : ℝ) repDemocracy
    refine ⟨v, hv, ?_⟩
    have h := guar_le_mu (p := ((1 : ℤ) : ℝ) / ((2 : ℤ) : ℝ)) (f := repDemocracy) hd2 v
      (by rw [← e2]; exact hv.1)
    rw [sum_abs_cf 1 2 (by norm_num) 216 (by norm_num) mu2Z repL repDemocracy repDemocracy_eq,
      comp_S2] at h
    norm_num at h ⊢
    linarith
  · -- V_{0.5}(M_9)
    have h := (hmaj (1 / 2) (by norm_num) (by norm_num) 9 (by decide) (by norm_num)).1
    have hv : (1 / 2 + 1 / 2 / 2 * probDiff01 ((9 - 1) / 2) (1 / 2) : ℝ) = 319 / 512 := by
      norm_num [probDiff01, binomPMF, Finset.sum_range_succ, Nat.choose]
    rwa [hv] at h

end

end Paper
