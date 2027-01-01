/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Gap.Gram
public import FactorWidthTwoPptChannelCompositions.Gap.Lists

/-! # The main estimate of Lemma 4.3(a)

Let `L` satisfy `LitNo L`, let `v` be a real vector on the `N = 25 M + 1` coordinates with at most
`K = k + ⌊k/256⌋` nonzero coordinates, `k = 12 M + 1`, and let `F(a, u)` be a vector of the range
of `F` with `|v_x - F(a, u)_x| ≤ e` at every coordinate. Then `|a| ≤ 8 e`. This is the argument
of the proof of Lemma 4.3(a) of the written proof, for real vectors and the sup norm of
`w = v - F(a, u)`; the exceptional indices are replaced by the pairs with both coordinates in the
support, the signs `σ_i` are the signs of `a u_i`, and the clauses are counted clause by clause. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Gap

open Finset

/-! ## Three real estimates -/

/-- Proof of Lemma 4.3(a), the step choosing `σ_i` from a pair coordinate outside the support. -/
theorem sign_est (a u e s : ℝ) (he : 0 ≤ e) (ha : 8 * e < |a|) (hs : s = 1 ∨ s = -1)
    (h : |a + s * u| ≤ e) : |u - (if 0 ≤ a * u then 1 else -1) * a| ≤ e := by
  rw [abs_le] at h ⊢
  rcases le_or_gt 0 a with h0 | h0
  · rw [abs_of_nonneg h0] at ha
    rcases hs with rfl | rfl
    · have hu : u < 0 := by linarith
      rw [ite_eq_right (by nlinarith)]
      constructor <;> linarith
    · have hu : 0 < u := by linarith
      rw [ite_eq_left (by nlinarith)]
      constructor <;> linarith
  · rw [abs_of_neg h0] at ha
    rcases hs with rfl | rfl
    · have hu : 0 < u := by linarith
      rw [ite_eq_right (by nlinarith)]
      constructor <;> linarith
    · have hu : u < 0 := by linarith
      rw [ite_eq_left (by nlinarith)]
      constructor <;> linarith

/-- Proof of Lemma 4.3(a), the step showing that every pair meets the support. -/
theorem pair_est (a u e : ℝ) (ha : 8 * e < |a|) (h1 : |a + u| ≤ e) (h2 : |a - u| ≤ e) :
    False := by
  rw [abs_le] at h1 h2
  rcases le_or_gt 0 a with h0 | h0
  · rw [abs_of_nonneg h0] at ha; linarith
  · rw [abs_of_neg h0] at ha; linarith

/-- Proof of Lemma 4.3(a), the step `|a| |(C σ)_c| ≤ 7 e` for a clause, together with Lemma 4.1(b).
-/
theorem clause_est (a e g p q X0 X1 X2 ug up uq : ℝ) (he : 0 ≤ e) (ha : 8 * e < |a|)
    (hg : g = 1 ∨ g = -1) (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1)
    (h0 : |X0 - g * a| ≤ e) (h1 : |X1 - g * a| ≤ e) (h2 : |X2 - g * a| ≤ e)
    (h3 : |ug - g * a| ≤ e) (h4 : |up - p * a| ≤ e) (h5 : |uq - q * a| ≤ e)
    (hC : |X0 + X1 + X2 + ug + up + uq| ≤ e) : False := by
  rw [abs_le] at h0 h1 h2 h3 h4 h5 hC
  rcases le_or_gt 0 a with ha0 | ha0
  · rw [abs_of_nonneg ha0] at ha
    rcases hg with rfl | rfl <;> rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      linarith
  · rw [abs_of_neg ha0] at ha
    rcases hg with rfl | rfl <;> rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      linarith

/-! ## The estimate -/

/-- The coordinate `x` of `F(a, u) = a f + R u`: `a f_x + ∑_{i ∈ I} R_x(i) u_i` (Section 4.2 of the
written proof). -/
def fVec (L : List (ℕ × Bool)) (M : ℕ) (a : ℝ) (u : ℕ × ℕ → ℝ) (x : ℕ) : ℝ :=
  a * fVal M x + ∑ i ∈ idxSet L M, (rowVal L M x i : ℝ) * u i

/-- The sign `σ_i` of the proof of Lemma 4.3(a): `1` if `a u_i ≥ 0`, `-1` otherwise. -/
noncomputable def noSign (a : ℝ) (u : ℕ × ℕ → ℝ) (i : ℕ × ℕ) : ℝ := if 0 ≤ a * u i then 1 else -1

/-- Needed for Lemma 4.1(b) inside the proof of Lemma 4.3(a). -/
theorem noSign_cases (a : ℝ) (u : ℕ × ℕ → ℝ) (i : ℕ × ℕ) :
    noSign a u i = 1 ∨ noSign a u i = -1 := by
  unfold noSign; split_ifs <;> simp

variable (L : List (ℕ × Bool))

/-- Section 4.2 of the written proof, the pairs `(a + u_i, a - u_i)` of `F(a, u)`. -/
theorem fVec_pair (a : ℝ) (u : ℕ × ℕ → ℝ) (j : ℕ) (hj : j < 12 * (L.length / 3)) :
    fVec L (L.length / 3) a u (2 * j + 1) = a + u (pairIdx L (L.length / 3) (2 * j + 1)) ∧
    fVec L (L.length / 3) a u (2 * j + 2) = a - u (pairIdx L (L.length / 3) (2 * j + 1)) := by
  set M := L.length / 3
  obtain ⟨k0, k5, k2, p2, s1, s2⟩ := pair_coords L M j hj
  have e1 := sum_rowVal_pair L M (2 * j + 1) (by omega) k0 k5 (β := ℝ) u
  have e2 := sum_rowVal_pair L M (2 * j + 2) (by omega) (by rw [k2]; exact k0)
    (by rw [k2]; exact k5) (β := ℝ) u
  rw [p2, s2] at e2
  rw [s1] at e1
  have f1 : fVal M (2 * j + 1) = 1 := by unfold fVal; rw [ite_eq_left (by omega)]
  have f2 : fVal M (2 * j + 2) = 1 := by unfold fVal; rw [ite_eq_left (by omega)]
  simp only [fVec, e1, e2, f1, f2]
  constructor <;> push_cast <;> ring

/-- Section 4.2 of the written proof, the last `M` coordinates `C u` of `F(a, u)`. -/
theorem fVec_clause (a : ℝ) (u : ℕ × ℕ → ℝ) (c : ℕ) (hc : c < L.length / 3) :
    fVec L (L.length / 3) a u (24 * (L.length / 3) + 1 + c) =
      (∑ r ∈ range 3, (slotSgn L (3 * c + r) : ℝ) * u (0, slotVar L (3 * c + r))) +
        u (1, 0) + u (2, 2 * c) + u (2, 2 * c + 1) := by
  set M := L.length / 3
  obtain ⟨k5, ki⟩ := clause_coord M c
  have e := sum_rowVal_clause L M (24 * M + 1 + c) (by omega) k5 (β := ℝ) u
  rw [ki] at e
  have f : fVal M (24 * M + 1 + c) = 0 := by unfold fVal; rw [ite_eq_right (by omega)]
  simp [fVec, e, f]

/-- Section 4.2 of the written proof, coordinate `0` of `F(a, u)`. -/
theorem fVec_zero (a : ℝ) (u : ℕ × ℕ → ℝ) : fVec L (L.length / 3) a u 0 = a := by
  have : ∀ i, rowVal L (L.length / 3) 0 i = 0 := fun i =>
    rowVal_kind0 L _ 0 (by simp [coordKind]) i
  simp [fVec, this, fVal]

/-- Lemma 4.3(a) of the written proof, the estimate `|a| ≤ 8 e`. -/
theorem no_core (hno : LitNo L) (v : ℕ → ℝ) (a : ℝ) (u : ℕ × ℕ → ℝ) (e : ℝ) (he : 0 ≤ e)
    (hw : ∀ x < 25 * (L.length / 3) + 1, |v x - fVec L (L.length / 3) a u x| ≤ e)
    (hsupp : ∑ x ∈ range (25 * (L.length / 3) + 1), (if v x ≠ 0 then 1 else 0) ≤
      12 * (L.length / 3) + 1 + (12 * (L.length / 3) + 1) / 256) :
    |a| ≤ 8 * e := by
  by_contra hlt
  push Not at hlt
  set M := L.length / 3 with hM
  obtain ⟨hM1, hcount⟩ := hno
  set ind : ℕ → ℕ := fun x => if v x ≠ 0 then 1 else 0 with hind
  have ind_le : ∀ x, ind x ≤ 1 := fun x => by simp only [ind]; split_ifs <;> simp
  -- coordinate `0`
  have h0 : ind 0 = 1 := by
    have := hw 0 (by omega)
    rw [fVec_zero] at this
    simp only [ind, ite_eq_left_iff, not_not]
    intro hv
    rw [hv, zero_sub, abs_neg] at this
    linarith
  -- pairs
  have hpair : ∀ j < 12 * M, ¬ (v (2 * j + 1) = 0 ∧ v (2 * j + 2) = 0) := by
    rintro j hj ⟨z1, z2⟩
    obtain ⟨f1, f2⟩ := fVec_pair L a u j hj
    have w1 := hw (2 * j + 1) (by omega)
    have w2 := hw (2 * j + 2) (by omega)
    rw [z1, f1, zero_sub, abs_neg] at w1
    rw [z2, f2, zero_sub, abs_neg] at w2
    exact pair_est a _ e hlt w1 w2
  have hpair1 : ∀ j < 12 * M, 1 ≤ pairSum ind j := by
    intro j hj
    have := hpair j hj
    simp only [pairSum, ind]
    split_ifs <;> simp_all
  have hsign : ∀ j < 12 * M, v (2 * j + 1) = 0 ∨ v (2 * j + 2) = 0 →
      |u (pairIdx L M (2 * j + 1)) - noSign a u (pairIdx L M (2 * j + 1)) * a| ≤ e := by
    intro j hj hz
    obtain ⟨f1, f2⟩ := fVec_pair L a u j hj
    rcases hz with z | z
    · have w := hw (2 * j + 1) (by omega)
      rw [z, f1, zero_sub, abs_neg] at w
      exact sign_est a _ e 1 he hlt (Or.inl rfl) (by simpa using w)
    · have w := hw (2 * j + 2) (by omega)
      rw [z, f2, zero_sub, abs_neg] at w
      exact sign_est a _ e (-1) he hlt (Or.inr rfl) (by simpa [sub_eq_add_neg] using w)
  have hzero : ∀ j < 12 * M, pairSum ind j ≤ 1 → v (2 * j + 1) = 0 ∨ v (2 * j + 2) = 0 := by
    intro j hj h
    simp only [pairSum, ind] at h
    by_contra hc
    push Not at hc
    simp [hc.1, hc.2] at h
  -- the assignment
  set σ := noSign a u
  let τ : ℕ → Bool := fun j => decide (σ (0, j) = -σ (1, 0))
  have hclause : ∀ c < M, 7 ≤ pairSum ind (3 * c) + pairSum ind (3 * c + 1) +
      pairSum ind (3 * c + 2) + pairSum ind (3 * M + c) + pairSum ind (4 * M + 2 * c) +
      pairSum ind (4 * M + 2 * c + 1) + ind (24 * M + 1 + c) +
      (if litSat L τ c = true then 1 else 0) := by
    intro c hc
    have p0 := hpair1 (3 * c) (by omega)
    have p1 := hpair1 (3 * c + 1) (by omega)
    have p2 := hpair1 (3 * c + 2) (by omega)
    have p3 := hpair1 (3 * M + c) (by omega)
    have p4 := hpair1 (4 * M + 2 * c) (by omega)
    have p5 := hpair1 (4 * M + 2 * c + 1) (by omega)
    by_contra hlt7
    have hs : litSat L τ c = false := by
      by_contra hs; simp only [Bool.not_eq_false] at hs; simp [hs] at hlt7; omega
    rw [hs] at hlt7
    simp only [Bool.false_eq_true, ite_false, add_zero] at hlt7
    have hi : ind (24 * M + 1 + c) = 0 := by omega
    have z0 := hsign _ (by omega) (hzero (3 * c) (by omega) (by omega))
    have z1 := hsign _ (by omega) (hzero (3 * c + 1) (by omega) (by omega))
    have z2 := hsign _ (by omega) (hzero (3 * c + 2) (by omega) (by omega))
    have z3 := hsign _ (by omega) (hzero (3 * M + c) (by omega) (by omega))
    have z4 := hsign _ (by omega) (hzero (4 * M + 2 * c) (by omega) (by omega))
    have z5 := hsign _ (by omega) (hzero (4 * M + 2 * c + 1) (by omega) (by omega))
    rw [pairIdx_slot L M _ (by omega)] at z0 z1 z2
    rw [pairIdx_g L M _ hc] at z3
    rw [pairIdx_priv L M _ (by omega)] at z4
    rw [show 4 * M + 2 * c + 1 = 4 * M + (2 * c + 1) by ring,
      pairIdx_priv L M _ (by omega)] at z5
    have hv : v (24 * M + 1 + c) = 0 := by
      simp only [ind, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hi; exact hi
    have wc := hw (24 * M + 1 + c) (by omega)
    rw [hv, fVec_clause L a u c hc, zero_sub, abs_neg] at wc
    simp only [sum_range_succ, sum_range_zero, zero_add] at wc
    -- falsified literals
    have hf : ∀ r < 3, (slotSgn L (3 * c + r) : ℝ) * σ (0, slotVar L (3 * c + r)) = σ (1, 0) := by
      intro r hr
      have hr' : τ (slotVar L (3 * c + r)) ≠ (L.getD (3 * c + r) (0, true)).2 := by
        intro h'
        have := (litSat_iff L τ c).mpr ⟨r, hr, h'⟩
        rw [hs] at this; exact Bool.false_ne_true this
      have hA : σ (0, slotVar L (3 * c + r)) = 1 ∨ σ (0, slotVar L (3 * c + r)) = -1 :=
        noSign_cases a u _
      have hG : σ (1, 0) = 1 ∨ σ (1, 0) = -1 := noSign_cases a u _
      simp only [τ] at hr'
      unfold slotSgn
      cases hb : (L.getD (3 * c + r) (0, true)).2
      · rw [hb] at hr'
        have h' : σ (0, slotVar L (3 * c + r)) = -σ (1, 0) := by simpa using hr'
        simp only [Bool.false_eq_true, ite_false, Int.cast_neg, Int.cast_one, h']
        ring
      · rw [hb] at hr'
        have h' : σ (0, slotVar L (3 * c + r)) ≠ -σ (1, 0) := by simpa using hr'
        simp only [ite_true, Int.cast_one, one_mul]
        rcases hA with h1 | h1 <;> rcases hG with h2 | h2 <;> rw [h1, h2] at h' <;> rw [h1, h2] <;>
          (exfalso; norm_num at h')
    have hX : ∀ r < 3, |(slotSgn L (3 * c + r) : ℝ) * u (0, slotVar L (3 * c + r)) -
        σ (1, 0) * a| ≤ e := by
      intro r hr
      rw [← hf r hr]
      have hz : |u (0, slotVar L (3 * c + r)) - σ (0, slotVar L (3 * c + r)) * a| ≤ e := by
        interval_cases r
        · simpa using z0
        · exact z1
        · exact z2
      rcases slotSgn_cases L (3 * c + r) with h | h <;> rw [h]
      · simpa using hz
      · rw [show ((-1 : ℤ) : ℝ) * u (0, slotVar L (3 * c + r)) -
          ((-1 : ℤ) : ℝ) * σ (0, slotVar L (3 * c + r)) * a =
          -(u (0, slotVar L (3 * c + r)) - σ (0, slotVar L (3 * c + r)) * a) by push_cast; ring,
          abs_neg]
        exact hz
    have hX0 := hX 0 (by omega)
    simp only [add_zero] at hX0 wc
    exact clause_est a e (σ (1, 0)) (σ (2, 2 * c)) (σ (2, 2 * c + 1)) _ _ _ _ _ _ he hlt
      (noSign_cases a u _) (noSign_cases a u _) (noSign_cases a u _) hX0
      (hX 1 (by omega)) (hX 2 (by omega)) z3 z4 z5 wc
  -- counting
  have hd := sum_coords M ind
  have hsat := hcount τ
  rw [length_filter_range, ← hM] at hsat
  have hsum1 : 7 * M ≤ ∑ c ∈ range M, (pairSum ind (3 * c) + pairSum ind (3 * c + 1) +
      pairSum ind (3 * c + 2) + pairSum ind (3 * M + c) + pairSum ind (4 * M + 2 * c) +
      pairSum ind (4 * M + 2 * c + 1) + ind (24 * M + 1 + c)) +
      ∑ c ∈ range M, (if litSat L τ c = true then 1 else 0) := by
    rw [← sum_add_distrib]
    calc 7 * M = ∑ _c ∈ range M, 7 := by simp; ring
      _ ≤ _ := sum_le_sum fun c hc => hclause c (mem_range.mp hc)
  have hsum2 : 6 * M ≤ ∑ t ∈ range (6 * M), pairSum ind (6 * M + t) := by
    calc 6 * M = ∑ _t ∈ range (6 * M), 1 := by simp
      _ ≤ _ := sum_le_sum fun t ht => hpair1 _ (by simp at ht; omega)
  have hs' : ∑ x ∈ range (25 * M + 1), ind x ≤ 12 * M + 1 + (12 * M + 1) / 256 := hsupp
  rw [hd, h0] at hs'
  omega

end FactorWidthTwoPptChannelCompositions.Gap
