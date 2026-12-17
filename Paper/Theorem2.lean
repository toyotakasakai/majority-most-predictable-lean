import Paper.Proofs

/-! # Theorem 2(a) — proof. -/

namespace Paper

open Finset

noncomputable section

/-! ## Part 1. Expectations over seen lists as a recursion over the list of votes. -/

/-- `Tl p l g = 𝔼[g(s(Y))]` when the votes are the list `l` (each seen with probability `p`). -/
def Tl (p : ℝ) : List SignType → (ℤ → ℝ) → ℝ
  | [], g => g 0
  | a :: l, g => p * Tl p l (fun j => g (j + a)) + (1 - p) * Tl p l g

lemma sum_seen_eq_Tl {p : ℝ} :
    ∀ (n : ℕ) (x : Votes n) (g : ℤ → ℝ),
      ∑ y : Seen n, g (sumS y) * condProb p y x = Tl p (List.ofFn x.1) g := by
  intro n
  induction n with
  | zero =>
    intro x g
    rw [Fintype.sum_unique]
    simp [sumS, condProb, Tl]
  | succ n ih =>
    intro x g
    let x' : Votes n := ⟨Fin.tail x.1, fun i => x.2 i.succ⟩
    rw [List.ofFn_succ, Tl]
    have hx' : List.ofFn (fun i : Fin n => x.1 i.succ) = List.ofFn x'.1 := rfl
    rw [hx', ← ih x', ← ih x']
    unfold Seen
    rw [sum_fin_succ_fun, sum_signType]
    simp only [sumS, condProb, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hx0 := x.2 0
    have e : ∀ (b : SignType) (y' : Fin n → SignType),
        g (((b : SignType) : ℤ) + ∑ i, ((y' i : SignType) : ℤ)) *
          (seeProb p (x.1 0) b * ∏ i, seeProb p (x.1 i.succ) (y' i))
        = seeProb p (x.1 0) b * (g (∑ i, ((y' i : SignType) : ℤ) + (b : ℤ)) *
            ∏ i, seeProb p (x'.1 i) (y' i)) := by
      intro b y'; rw [add_comm]; simp only [x', Fin.tail]; ring
    simp only [e, ← Finset.mul_sum]
    rcases vote_cases x 0 with h | h
    · rw [h]; simp [seeProb]; ring
    · rw [h]; simp [seeProb]; ring

/-! ## Part 2. Binomial sums. -/

lemma binomPMF_succ_zero (a : ℕ) (p : ℝ) : binomPMF (a + 1) p 0 = (1 - p) * binomPMF a p 0 := by
  simp [binomPMF]; ring

lemma binomPMF_succ_succ (a : ℕ) (p : ℝ) (k : ℕ) :
    binomPMF (a + 1) p (k + 1) = p * binomPMF a p k + (1 - p) * binomPMF a p (k + 1) := by
  unfold binomPMF
  rw [Nat.choose_succ_succ, Nat.cast_add]
  rcases lt_or_ge k a with hk | hk
  · have e1 : a + 1 - (k + 1) = a - k := by omega
    have e2 : a - k = (a - (k + 1)) + 1 := by omega
    rw [e1, e2, pow_succ, pow_succ]; ring
  · have : a.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this]
    have e1 : a + 1 - (k + 1) = a - k := by omega
    rw [e1, pow_succ]; simp; ring

lemma binomPMF_eq_zero {a k : ℕ} (p : ℝ) (h : a < k) : binomPMF a p k = 0 := by
  simp [binomPMF, Nat.choose_eq_zero_of_lt h]

/-- One binomial step: `𝔼 F(B_{a+1}) = p 𝔼 F(B_a + 1) + (1-p) 𝔼 F(B_a)`. -/
lemma binom_step (a : ℕ) (p : ℝ) (F : ℕ → ℝ) :
    ∑ k ∈ range (a + 2), binomPMF (a + 1) p k * F k
      = p * ∑ k ∈ range (a + 1), binomPMF a p k * F (k + 1)
        + (1 - p) * ∑ k ∈ range (a + 1), binomPMF a p k * F k := by
  rw [Finset.sum_range_succ']
  simp only [binomPMF_succ_succ, binomPMF_succ_zero, add_mul, Finset.sum_add_distrib]
  have h2 : ∑ k ∈ range (a + 1), binomPMF a p k * F k
      = ∑ k ∈ range (a + 1), binomPMF a p (k + 1) * F (k + 1) + binomPMF a p 0 * F 0 := by
    have := Finset.sum_range_succ' (fun k => binomPMF a p k * F k) (a + 1)
    rw [Finset.sum_range_succ _ (a + 1), binomPMF_eq_zero p (lt_add_one a), zero_mul,
      add_zero] at this
    exact this
  rw [h2]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

lemma Tl_replicate_append (p : ℝ) (c : SignType) (l : List SignType) :
    ∀ (a : ℕ) (g : ℤ → ℝ), Tl p (List.replicate a c ++ l) g
      = ∑ k ∈ range (a + 1), binomPMF a p k * Tl p l (fun j => g (j + (c : ℤ) * k)) := by
  intro a
  induction a with
  | zero => intro g; simp [binomPMF]
  | succ a ih =>
    intro g
    rw [List.replicate_succ, List.cons_append, Tl, ih, ih,
      binom_step a p (fun k => Tl p l (fun j => g (j + (c : ℤ) * k)))]
    congr 2
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 2; funext j; congr 1; push_cast; ring

/-- `R_m(g) = 𝔼 g(B - B')`. -/
def Rg (m : ℕ) (p : ℝ) (g : ℤ → ℝ) : ℝ :=
  ∑ k ∈ range (m + 1), binomPMF m p k * ∑ l ∈ range (m + 1), binomPMF m p l * g ((k : ℤ) - l)

lemma Tl_pair (m : ℕ) (p : ℝ) (g : ℤ → ℝ) :
    Tl p (List.replicate m 1 ++ List.replicate m (-1)) g = Rg m p g := by
  rw [Tl_replicate_append]
  unfold Rg
  refine Finset.sum_congr rfl (fun k _ => ?_)
  congr 1
  rw [← List.append_nil (List.replicate m (-1)), Tl_replicate_append]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp only [Tl, SignType.coe_one, SignType.coe_neg]; congr 2; ring

lemma Rg_add (m : ℕ) (p : ℝ) (g h : ℤ → ℝ) :
    Rg m p (fun j => g j + h j) = Rg m p g + Rg m p h := by
  unfold Rg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun l _ => by ring)

lemma Rg_swap (m : ℕ) (p : ℝ) (g : ℤ → ℝ) : Rg m p g = Rg m p (fun j => g (-j)) := by
  unfold Rg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [neg_sub]; ring

lemma Rg_odd (m : ℕ) (p : ℝ) (g : ℤ → ℝ) (hg : ∀ j, g (-j) = -g j) : Rg m p g = 0 := by
  have h := Rg_swap m p g
  have h2 : Rg m p (fun j => g (-j)) = -Rg m p g := by
    unfold Rg
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun l _ => by
      show binomPMF m p l * g (-((k : ℤ) - l)) = _
      rw [hg]; ring)
  linarith

/-- The sign function on integers, as `d*` uses it. -/
def sgnZ (j : ℤ) : ℝ := if 0 < j then 1 else if j = 0 then 0 else -1

def ind01 (j : ℤ) : ℝ := if j = 0 ∨ j = 1 then 1 else 0

lemma probDiff01_eq (m : ℕ) (p : ℝ) : probDiff01 m p = Rg m p ind01 := by
  unfold probDiff01 Rg ind01
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  split_ifs <;> ring

/-- `𝔼[sgn(W + 1)] = ℙ(W ∈ {0,1})` and `𝔼[sgn W] = 0` for `W = B - B'`. -/
lemma Rg_sgn (m : ℕ) (p : ℝ) :
    Rg m p (fun j => sgnZ (j + 1)) = Rg m p ind01 ∧ Rg m p sgnZ = 0 := by
  constructor
  · let h : ℤ → ℝ := fun j => (if 2 ≤ j then 1 else 0) - (if j ≤ -2 then 1 else 0)
    have e : (fun j => sgnZ (j + 1)) = fun j => ind01 j + h j := by
      funext j; unfold sgnZ ind01; simp only [h]
      split_ifs <;> (try norm_num) <;> omega
    rw [e, Rg_add, Rg_odd m p h (fun j => by simp only [h]; split_ifs <;> (try norm_num) <;> omega),
      add_zero]
  · exact Rg_odd m p sgnZ (fun j => by unfold sgnZ; split_ifs <;> (try norm_num) <;> omega)

/-! ## Part 3. The value `V_p(M_n)`. -/

/-- A list with margin one: the first `m + 1` votes are `1`, the others `-1`. -/
def xOne (m : ℕ) : Votes (2 * m + 1) :=
  ⟨fun i => if i.val ≤ m then 1 else -1, fun i => by dsimp only; split_ifs <;> decide⟩

lemma ofFn_xOne (m : ℕ) :
    List.ofFn (xOne m).1 = 1 :: (List.replicate m 1 ++ List.replicate m (-1)) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn, xOne]
    rcases i with _ | i
    · simp
    · simp only [List.getElem_cons_succ, List.getElem_append, List.length_replicate,
        List.getElem_replicate]
      split_ifs <;> first | rfl | omega

lemma sumV_xOne (m : ℕ) : sumV (xOne m) = 1 := by
  have h := sumV_eq_pos (xOne m)
  have hp : pos (xOne m) = m + 1 := by
    unfold pos
    have : Finset.univ.filter (fun i : Fin (2 * m + 1) => (xOne m).1 i = 1)
        = Finset.univ.filter (fun i : Fin (2 * m + 1) => i.val < m + 1) := by
      ext i; simp [xOne]
    rw [this, Fin.card_filter_val_lt]
    omega
  rw [hp] at h; push_cast at h; omega

lemma Ed_xOne (m : ℕ) (p : ℝ) : Ed p (xOne m) = p * probDiff01 m p := by
  have h1 : Ed p (xOne m) = ∑ y : Seen (2 * m + 1), sgnZ (sumS y) * condProb p y (xOne m) := rfl
  rw [h1, sum_seen_eq_Tl, ofFn_xOne, Tl, Tl_pair, Tl_pair]
  obtain ⟨hA, hB⟩ := Rg_sgn m p
  have : (fun j : ℤ => sgnZ (j + ((1 : SignType) : ℤ))) = fun j => sgnZ (j + 1) := by
    funext j; simp
  rw [this, hA, hB, probDiff01_eq]; ring

lemma V_majority (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsGreatest (guarSet p (majority (2 * m + 1))) (1 / 2 + p / 2 * probDiff01 m p) := by
  have hn : Odd (2 * m + 1) := ⟨m, rfl⟩
  obtain ⟨hl, heq⟩ := guar_majority hn hp0 hp1 (xOne m) (sumV_xOne m)
  have hv : (1 + Ed p (xOne m)) / 2 = 1 / 2 + p / 2 * probDiff01 m p := by
    rw [Ed_xOne]; ring
  rw [← hv]
  refine ⟨⟨_, sampleMajority_isForecast, hl⟩, fun u hu => ?_⟩
  rw [← heq]
  exact guar_le hn hp0 hp1 majority_isRule majority_anonymous (majority_neutral hn) u hu

/-! ## Part 4. From `n` to `n + 2`. -/

lemma Rg_eq_of (a : ℕ) (p : ℝ) (h : ℤ → ℝ) (G : ℕ → ℕ → ℝ)
    (hG : ∀ k l, G k l = h ((k : ℤ) - l)) :
    ∑ k ∈ range (a + 1), binomPMF a p k * ∑ l ∈ range (a + 1), binomPMF a p l * G k l = Rg a p h := by
  unfold Rg
  simp only [hG]

lemma Rg_succ (a : ℕ) (p : ℝ) (g : ℤ → ℝ) :
    Rg (a + 1) p g = (p * p + (1 - p) * (1 - p)) * Rg a p g
      + p * (1 - p) * Rg a p (fun j => g (j + 1)) + p * (1 - p) * Rg a p (fun j => g (j - 1)) := by
  have inner : ∀ k : ℕ, ∑ l ∈ range (a + 2), binomPMF (a + 1) p l * g ((k : ℤ) - l)
      = p * ∑ l ∈ range (a + 1), binomPMF a p l * g ((k : ℤ) - (l + 1 : ℕ))
        + (1 - p) * ∑ l ∈ range (a + 1), binomPMF a p l * g ((k : ℤ) - l) :=
    fun k => binom_step a p (fun l => g ((k : ℤ) - l))
  unfold Rg
  simp only [show a + 1 + 1 = a + 2 by ring, inner]
  rw [binom_step a p (fun k => p * ∑ l ∈ range (a + 1), binomPMF a p l * g ((k : ℤ) - (l + 1 : ℕ))
        + (1 - p) * ∑ l ∈ range (a + 1), binomPMF a p l * g ((k : ℤ) - l))]
  simp only [mul_add, Finset.sum_add_distrib]
  have e1 : ∑ k ∈ range (a + 1), binomPMF a p k * (p * ∑ l ∈ range (a + 1),
      binomPMF a p l * g (((k + 1 : ℕ) : ℤ) - (l + 1 : ℕ))) = p * Rg a p g := by
    rw [← Rg_eq_of a p g (fun k l => g (((k + 1 : ℕ) : ℤ) - (l + 1 : ℕ))) (fun k l => by
      congr 1; push_cast; ring), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have e2 : ∑ k ∈ range (a + 1), binomPMF a p k * ((1 - p) * ∑ l ∈ range (a + 1),
      binomPMF a p l * g (((k + 1 : ℕ) : ℤ) - l)) = (1 - p) * Rg a p (fun j => g (j + 1)) := by
    rw [← Rg_eq_of a p (fun j => g (j + 1)) (fun k l => g (((k + 1 : ℕ) : ℤ) - l)) (fun k l => by
      congr 1; push_cast; ring), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have e3 : ∑ k ∈ range (a + 1), binomPMF a p k * (p * ∑ l ∈ range (a + 1),
      binomPMF a p l * g ((k : ℤ) - (l + 1 : ℕ))) = p * Rg a p (fun j => g (j - 1)) := by
    rw [← Rg_eq_of a p (fun j => g (j - 1)) (fun k l => g ((k : ℤ) - (l + 1 : ℕ))) (fun k l => by
      congr 1; push_cast; ring), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have e4 : ∑ k ∈ range (a + 1), binomPMF a p k * ((1 - p) * ∑ l ∈ range (a + 1),
      binomPMF a p l * g ((k : ℤ) - l)) = (1 - p) * Rg a p g := by
    rw [← Rg_eq_of a p g (fun k l => g ((k : ℤ) - l)) (fun k l => rfl), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [e1, e2, e3, e4]
  unfold Rg
  ring

def indZ (i j : ℤ) : ℝ := if j = i then 1 else 0

lemma Rg_ind_neg (a : ℕ) (p : ℝ) (i : ℤ) : Rg a p (indZ (-i)) = Rg a p (indZ i) := by
  rw [Rg_swap]
  congr 1; funext j; unfold indZ
  by_cases h : j = i <;> simp [h] <;> omega

lemma binom_sq_sum (a : ℕ) (p : ℝ) : Rg a p (indZ 0) = ∑ k ∈ range (a + 1), binomPMF a p k ^ 2 := by
  unfold Rg indZ
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have : ∀ l ∈ range (a + 1), binomPMF a p l * (if (k : ℤ) - l = 0 then 1 else 0)
      = if k = l then binomPMF a p l else 0 := by
    intro l _
    by_cases h : k = l
    · subst h; simp
    · rw [if_neg (by omega), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq, if_pos hk]; ring

lemma binom_two_sum (a : ℕ) (p : ℝ) :
    Rg a p (indZ 2) = ∑ l ∈ range (a + 1), binomPMF a p (l + 2) * binomPMF a p l := by
  unfold Rg indZ
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  have : ∀ k ∈ range (a + 1), binomPMF a p k * (binomPMF a p l * (if (k : ℤ) - l = 2 then 1 else 0))
      = if l + 2 = k then binomPMF a p (l + 2) * binomPMF a p l else 0 := by
    intro k _
    by_cases h : l + 2 = k
    · subst h; rw [if_pos (by push_cast; ring), if_pos rfl]; ring
    · rw [if_neg (by omega), if_neg h]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [binomPMF_eq_zero p (by simp at h; omega), zero_mul]

lemma r2_lt_r0 (a : ℕ) {p : ℝ} (hp1 : p < 1) : Rg a p (indZ 2) < Rg a p (indZ 0) := by
  rw [binom_two_sum, binom_sq_sum]
  set b := binomPMF a p
  have hb0 : 0 < b 0 := by simp [b, binomPMF]; exact pow_pos (by linarith) _
  have amgm : ∀ l ∈ range (a + 1), b (l + 2) * b l ≤ (b (l + 2) ^ 2 + b l ^ 2) / 2 :=
    fun l _ => by nlinarith [sq_nonneg (b (l + 2) - b l)]
  have hshift : ∑ l ∈ range (a + 1), b (l + 2) ^ 2 + b 0 ^ 2 + b 1 ^ 2
      = ∑ k ∈ range (a + 1), b k ^ 2 := by
    have h1 := Finset.sum_range_succ' (fun k => b k ^ 2) (a + 2)
    have h2 := Finset.sum_range_succ' (fun k => b (k + 1) ^ 2) (a + 1)
    have h3 : ∑ k ∈ range (a + 3), b k ^ 2 = ∑ k ∈ range (a + 1), b k ^ 2 := by
      have z1 : b (a + 1) = 0 := binomPMF_eq_zero p (by omega)
      have z2 : b (a + 2) = 0 := binomPMF_eq_zero p (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, z1, z2]
      ring
    rw [show a + 2 + 1 = a + 3 by ring, h3, h2] at h1
    linarith
  have := Finset.sum_le_sum amgm
  rw [← Finset.sum_div, Finset.sum_add_distrib] at this
  nlinarith [sq_nonneg (b 1), sq_pos_of_pos hb0]

lemma probDiff01_succ_lt (m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    probDiff01 (m + 1) p < probDiff01 m p := by
  rw [probDiff01_eq, probDiff01_eq]
  have hsplit : ∀ c : ℤ, (fun j => ind01 (j + c)) = fun j => indZ (-c) j + indZ (1 - c) j := by
    intro c; funext j; unfold ind01 indZ; split_ifs <;> (try norm_num) <;> omega
  have h01 : ind01 = fun j => indZ 0 j + indZ 1 j := by
    funext j; unfold ind01 indZ; split_ifs <;> (try norm_num) <;> omega
  rw [Rg_succ]
  have hp : (fun j => ind01 (j + 1)) = fun j => indZ (-1) j + indZ 0 j := by
    rw [hsplit 1]; norm_num
  have hm : (fun j => ind01 (j - 1)) = fun j => indZ 1 j + indZ 2 j := by
    have := hsplit (-1); simp only [sub_eq_add_neg] at this ⊢; rw [this]; norm_num
  rw [hp, hm, h01, Rg_add, Rg_add, Rg_add, Rg_ind_neg]
  have key := r2_lt_r0 m hp1
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  nlinarith

theorem theorem2a : Theorem2a := by
  intro p hp0 hp1 n hn hn3
  obtain ⟨m, rfl⟩ := hn
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm]
  refine ⟨V_majority m hp0.le hp1.le, 1 / 2 + p / 2 * probDiff01 (m + 1) p, ?_, ?_⟩
  · have : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by ring
    rw [this]
    exact V_majority (m + 1) hp0.le hp1.le
  · have := probDiff01_succ_lt m hp0 hp1
    nlinarith

end

end Paper
