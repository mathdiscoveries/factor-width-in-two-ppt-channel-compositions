/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Rounding a positive semidefinite matrix to signs

The first step of the construction of the base graph, which replaces the Ramanujan graphs of
Section 2.3 of the written proof. Let `P` be a real positive semidefinite matrix with diagonal
entries at most `1`, and let `(s i, t i)`, `i ∈ I`, be finitely many pairs of indices with
`P (s i) (t i) ≤ -24/25`. Then there are signs `x v ∈ {1, -1}` with
`∑ i, x (s i) x (t i) ≤ -|I| / 36` (`exists_signs`).

The proof writes `P = ∑ k, A k (A k)ᵀ` and takes the random vector `X v = ∑ k, ε k A k v` with independent
uniform signs `ε k`, as a finite average over all sign vectors. Its second moments are the entries
of `P` and its fourth moments are at most `3 (P v v)²`. The values of `X` are cut off at `±3`, some
sign vector does at least as well as the average, and a function that is affine in each coordinate
takes its least value on a cube at a vertex. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.BaseGraph

open Finset Matrix

/-- The sign `1` or `-1` of a Boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Squares of signs, used in the moment computations. -/
lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

/-- The sum of a function over all sign vectors of length `n + 1`, split at the first sign. -/
lemma sum_cube_succ {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ ε, F ε = ∑ ε : Fin n → Bool, (F (Fin.cons true ε) + F (Fin.cons false ε)) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← sum_add_distrib]
  rfl

/-- The second moment of a random signed sum. -/
lemma sum_mul_signed : ∀ {n : ℕ} (a b : Fin n → ℝ),
    ∑ ε : Fin n → Bool, (∑ k, sgn (ε k) * a k) * (∑ k, sgn (ε k) * b k) =
      2 ^ n * ∑ k, a k * b k := by
  intro n
  induction n with
  | zero => intro a b; simp
  | succ n ih =>
    intro a b
    have h := ih (fun k => a k.succ) (fun k => b k.succ)
    have e : ∀ ε : Fin n → Bool, ∀ c : Bool, ∀ d : Fin (n + 1) → ℝ,
        ∑ k, sgn ((Fin.cons c ε : Fin (n + 1) → Bool) k) * d k =
          sgn c * d 0 + ∑ k, sgn (ε k) * d k.succ := by
      intro ε c d
      rw [Fin.sum_univ_succ]; simp
    rw [sum_cube_succ, Fin.sum_univ_succ]
    simp only [e]
    have e2 : ∀ ε : Fin n → Bool,
        (sgn true * a 0 + ∑ k, sgn (ε k) * a k.succ) * (sgn true * b 0 + ∑ k, sgn (ε k) * b k.succ)
        + (sgn false * a 0 + ∑ k, sgn (ε k) * a k.succ) *
          (sgn false * b 0 + ∑ k, sgn (ε k) * b k.succ) =
        2 * (a 0 * b 0) + 2 * ((∑ k, sgn (ε k) * a k.succ) * ∑ k, sgn (ε k) * b k.succ) := by
      intro ε; simp only [sgn, ite_true, Bool.false_eq_true, ite_false]; ring
    simp only [e2, sum_add_distrib, ← mul_sum, h, sum_const, card_univ, Fintype.card_pi,
      Fintype.card_bool, prod_const, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- The fourth moment of a random signed sum. -/
lemma sum_signed_pow_four : ∀ {n : ℕ} (a : Fin n → ℝ),
    ∑ ε : Fin n → Bool, (∑ k, sgn (ε k) * a k) ^ 4 ≤ 2 ^ n * (3 * (∑ k, a k ^ 2) ^ 2) := by
  intro n
  induction n with
  | zero => intro a; simp
  | succ n ih =>
    intro a
    have h := ih (fun k => a k.succ)
    have h2 := sum_mul_signed (fun k => a k.succ) (fun k => a k.succ)
    have e : ∀ ε : Fin n → Bool, ∀ c : Bool,
        ∑ k, sgn ((Fin.cons c ε : Fin (n + 1) → Bool) k) * a k =
          sgn c * a 0 + ∑ k, sgn (ε k) * a k.succ := by
      intro ε c
      rw [Fin.sum_univ_succ]; simp
    rw [sum_cube_succ, Fin.sum_univ_succ]
    simp only [e]
    have e2 : ∀ ε : Fin n → Bool,
        (sgn true * a 0 + ∑ k, sgn (ε k) * a k.succ) ^ 4
        + (sgn false * a 0 + ∑ k, sgn (ε k) * a k.succ) ^ 4 =
        2 * a 0 ^ 4 + 12 * a 0 ^ 2 * ((∑ k, sgn (ε k) * a k.succ) * ∑ k, sgn (ε k) * a k.succ) +
          2 * (∑ k, sgn (ε k) * a k.succ) ^ 4 := by
      intro ε; simp only [sgn, ite_true, Bool.false_eq_true, ite_false]; ring
    simp only [e2, sum_add_distrib, ← mul_sum, h2, sum_const, card_univ, Fintype.card_pi,
      Fintype.card_bool, prod_const, Fintype.card_fin, nsmul_eq_mul]
    simp only [← sq] at h ⊢
    set S := ∑ k : Fin n, a k.succ ^ 2
    have h0 : (0 : ℝ) ≤ 2 ^ n * a 0 ^ 4 := by positivity
    have h1 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
    push_cast
    rw [h1]
    nlinarith

/-- The cut-off at `±3`. -/
noncomputable def cut (x : ℝ) : ℝ := max (-3) (min x 3)

/-- The cut-off takes values in `[-3, 3]`. -/
lemma abs_cut_le (x : ℝ) : |cut x| ≤ 3 := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

/-- The lower bound for the square of the cut-off by the second and fourth powers. -/
lemma le_cut_sq (x : ℝ) : x ^ 2 - x ^ 4 / 9 ≤ cut x ^ 2 := by
  unfold cut
  rcases le_total x 3 with h | h
  · rcases le_total (-3) x with h' | h'
    · rw [min_eq_left h, max_eq_right h']
      nlinarith [sq_nonneg (x ^ 2)]
    · rw [min_eq_left h, max_eq_left h']
      have : 9 ≤ x ^ 2 := by nlinarith
      nlinarith
  · rw [min_eq_right h, max_eq_right (by norm_num)]
    have : 9 ≤ x ^ 2 := by nlinarith
    nlinarith

/-- The cut-off is odd and does not increase distances. -/
lemma abs_cut_add_cut_le (x y : ℝ) : |cut x + cut y| ≤ |x + y| := by
  unfold cut
  rcases le_total x 3 with h1 | h1 <;> rcases le_total y 3 with h2 | h2 <;>
    simp only [min_eq_left h1, min_eq_right h1, min_eq_left h2, min_eq_right h2] <;>
    rcases le_total (-3) x with h3 | h3 <;> rcases le_total (-3) y with h4 | h4 <;>
    simp only [max_eq_right h3, max_eq_left h3, max_eq_right h4, max_eq_left h4,
      max_eq_right (show (-3 : ℝ) ≤ 3 by norm_num)] <;>
    rcases abs_cases (x + y) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [abs_le] <;>
    constructor <;> linarith

/-- The pointwise estimate behind the rounding: a product of two cut-off values of numbers that
nearly cancel is negative. -/
lemma cut_mul_cut_le (x y : ℝ) :
    cut x * cut y ≤ -(1 / 2) * (x ^ 2 - x ^ 4 / 9) + 1 / 2 * (x + y) ^ 2 := by
  have h1 := le_cut_sq x
  have h2 : (cut x + cut y) ^ 2 ≤ (x + y) ^ 2 := sq_le_sq.mpr (abs_cut_add_cut_le x y)
  nlinarith [sq_nonneg (cut y)]

/-- A function on a cube that is affine in each coordinate is at least its value at some vertex:
the case of the sum of the products over pairs of distinct coordinates. -/
lemma exists_signs_of_mem_cube {V I : Type*} [Fintype V] [Fintype I] (s t : I → V)
    (hst : ∀ i, s i ≠ t i) (y : V → ℝ) (hy : ∀ v, |y v| ≤ 1) :
    ∃ x : V → Bool, ∑ i, sgn (x (s i)) * sgn (x (t i)) ≤ ∑ i, y (s i) * y (t i) := by
  classical
  have key : ∀ A : Finset V, ∃ z : V → ℝ, (∀ v ∈ A, z v = 1 ∨ z v = -1) ∧ (∀ v, |z v| ≤ 1) ∧
      ∑ i, z (s i) * z (t i) ≤ ∑ i, y (s i) * y (t i) := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact ⟨y, by simp, hy, le_rfl⟩
    | insert a A ha ih =>
      obtain ⟨z, hz1, hz2, hz3⟩ := ih
      -- the coefficient of the coordinate `a`
      let g : V → ℝ := Function.update z a 0
      let L : ℝ := ∑ i, ((if s i = a then g (t i) else 0) + (if t i = a then g (s i) else 0))
      let R : ℝ := ∑ i, g (s i) * g (t i)
      have hval : ∀ c : ℝ, ∑ i, Function.update z a c (s i) * Function.update z a c (t i) =
          c * L + R := by
        intro c
        simp only [L, R, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        have hne := hst i
        by_cases h1 : s i = a
        · have h2 : t i ≠ a := fun h => hne (h1.trans h.symm)
          simp [g, h1, h2]
        · by_cases h2 : t i = a
          · simp [g, h1, h2]; ring
          · simp [g, h1, h2]
      have hz : ∑ i, z (s i) * z (t i) = z a * L + R := by
        rw [← hval (z a), Function.update_eq_self]
      have hza := abs_le.mp (hz2 a)
      obtain ⟨c, hc, hcL⟩ : ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ c * L ≤ z a * L := by
        rcases le_total 0 L with h | h
        · exact ⟨-1, Or.inr rfl, by nlinarith⟩
        · exact ⟨1, Or.inl rfl, by nlinarith⟩
      refine ⟨Function.update z a c, ?_, ?_, ?_⟩
      · intro v hv
        by_cases hva : v = a
        · subst hva; simpa using hc
        · rw [Function.update_of_ne hva]
          exact hz1 v ((mem_insert.mp hv).resolve_left hva)
      · intro v
        by_cases hva : v = a
        · subst hva
          rcases hc with rfl | rfl <;> simp
        · rw [Function.update_of_ne hva]; exact hz2 v
      · rw [hval c]; linarith
  obtain ⟨z, hz1, -, hz3⟩ := key univ
  refine ⟨fun v => decide (z v = 1), le_trans (le_of_eq ?_) hz3⟩
  have : ∀ v, sgn (decide (z v = 1)) = z v := by
    intro v
    rcases hz1 v (mem_univ v) with h | h
    · simp [sgn, h]
    · rw [h]; norm_num [sgn]
  simp only [this]

/-- A positive semidefinite matrix whose entries at the given pairs are nearly `-1` rounds to
signs with a definite surplus of opposite pairs. -/
theorem exists_signs {V I : Type*} [Fintype V] [Fintype I] (s t : I → V) (hst : ∀ i, s i ≠ t i)
    {P : Matrix V V ℝ} (hP : P.PosSemidef) (hdiag : ∀ v, P v v ≤ 1)
    (hedge : ∀ i, P (s i) (t i) ≤ -(24 / 25)) :
    ∃ x : V → Bool, ∑ i, sgn (x (s i)) * sgn (x (t i)) ≤ -(1 / 36) * Fintype.card I := by
  classical
  obtain ⟨n, A, hA⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hP
  let a : V → Fin n → ℝ := fun v k => A k v
  have hPa : ∀ u v, P u v = ∑ k, a u k * a v k := by
    intro u v
    rw [hA, Matrix.sum_apply]
    simp [a, vecMulVec_apply]
  let X : (Fin n → Bool) → V → ℝ := fun ε v => ∑ k, sgn (ε k) * a v k
  have hX2 : ∀ u v, ∑ ε, X ε u * X ε v = 2 ^ n * P u v := fun u v => by
    rw [hPa]; exact sum_mul_signed _ _
  have hX4 : ∀ v, ∑ ε, X ε v ^ 4 ≤ 2 ^ n * 3 := by
    intro v
    refine (sum_signed_pow_four (a v)).trans ?_
    have h1 : ∑ k, a v k ^ 2 = P v v := by rw [hPa]; simp only [sq]
    have h2 : 0 ≤ P v v := by rw [← h1]; positivity
    rw [h1]
    have : (P v v) ^ 2 ≤ 1 := by nlinarith [hdiag v]
    have h3 : (0 : ℝ) < 2 ^ n := by positivity
    nlinarith
  have hedge_avg : ∀ i, ∑ ε, cut (X ε (s i)) * cut (X ε (t i)) ≤ 2 ^ n * (-(1 / 4)) := by
    intro i
    have h1 : ∑ ε, cut (X ε (s i)) * cut (X ε (t i)) ≤
        ∑ ε, (-(1 / 2) * (X ε (s i) ^ 2 - X ε (s i) ^ 4 / 9) +
          1 / 2 * (X ε (s i) + X ε (t i)) ^ 2) := sum_le_sum fun ε _ => cut_mul_cut_le _ _
    have h2 : ∑ ε, (-(1 / 2) * (X ε (s i) ^ 2 - X ε (s i) ^ 4 / 9) +
          1 / 2 * (X ε (s i) + X ε (t i)) ^ 2) =
        1 / 18 * ∑ ε, X ε (s i) ^ 4 + 1 / 2 * ∑ ε, X ε (t i) * X ε (t i) +
          ∑ ε, X ε (s i) * X ε (t i) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun ε _ => by ring
    -- `0 ≤ ∑ (X_s + (24/25) X_t)²` bounds the diagonal entry at `s i` from below
    have h3 : 0 ≤ ∑ ε, (X ε (s i) + 24 / 25 * X ε (t i)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h4 : ∑ ε, (X ε (s i) + 24 / 25 * X ε (t i)) ^ 2 =
        ∑ ε, X ε (s i) * X ε (s i) + 48 / 25 * ∑ ε, X ε (s i) * X ε (t i) +
          (24 / 25) ^ 2 * ∑ ε, X ε (t i) * X ε (t i) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun ε _ => by ring
    rw [h2] at h1
    rw [h4] at h3
    rw [hX2, hX2, hX2] at h3
    rw [hX2, hX2] at h1
    have h5 := hX4 (s i)
    have h6 : (0 : ℝ) < 2 ^ n := by positivity
    have h7 := mul_le_mul_of_nonneg_left (hedge i) h6.le
    have h8 := mul_le_mul_of_nonneg_left (hdiag (t i)) h6.le
    linarith
  obtain ⟨ε, -, hε⟩ : ∃ ε ∈ (univ : Finset (Fin n → Bool)),
      ∑ i, cut (X ε (s i)) * cut (X ε (t i)) ≤ -(1 / 4) * Fintype.card I := by
    refine exists_le_of_sum_le univ_nonempty ?_
    rw [sum_comm]
    refine (sum_le_sum fun i _ => hedge_avg i).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_pi, Fintype.card_bool, prod_const,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨x, hx⟩ := exists_signs_of_mem_cube s t hst (fun v => cut (X ε v) / 3) fun v => by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 3 by norm_num), div_le_one (by norm_num)]
    exact abs_cut_le _
  refine ⟨x, hx.trans ?_⟩
  have : ∑ i, cut (X ε (s i)) / 3 * (cut (X ε (t i)) / 3) =
      1 / 9 * ∑ i, cut (X ε (s i)) * cut (X ε (t i)) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [this]
  linarith

end FactorWidthTwoPptChannelCompositions.BaseGraph
