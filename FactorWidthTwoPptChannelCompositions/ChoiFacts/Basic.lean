/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # The Choi matrix of a DOC map as a real matrix

The real matrix `choiR T` has entry `A_ki` at `((i, k), (i, k))`, `B_kl` at `((k, k), (l, l))`
for `k ≠ l`, `C_kl` at `((l, k), (k, l))` for `k ≠ l`, and `0` elsewhere; the Choi matrix of
`docMap T` is its image under `ℝ → ℂ` (the entry list in the proof of Lemma 1.2 of the written
proof). For every real DOC triple (`IsRealDOC`) with `A ≥ 0` entrywise, `B` positive
semidefinite and `C_ij² ≤ A_ij A_ji` for `i ≠ j`, the matrix `choiR T` is positive
semidefinite. Also: the product `choiR T *ᵥ x` when `B_ii = A_ii` for all `i`, and the
nonnegativity of the quadratic form of a real `2 × 2` matrix `[[a, c], [c, b]]` with `a, b ≥ 0`
and `c² ≤ ab`. The image under `ℝ → ℂ` of a positive semidefinite real matrix is positive
semidefinite. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace ChoiFacts

open Matrix
open scoped ComplexOrder

/-- The real matrix whose image in `ℂ` is the Choi matrix of `docMap T`: its entry at
`((i, k), (j, l))` is `[i = j] A_ki` when `k = l`, and
`[i = k ∧ j = l] B_kl + [i = l ∧ j = k] C_kl` when `k ≠ l`. -/
def choiR {d : ℕ} (T : DOCTriple d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ :=
  Matrix.of fun p q =>
    if p.2 = q.2 then (if p.1 = q.1 then T.A p.2 p.1 else 0)
    else (if p.1 = p.2 ∧ q.1 = q.2 then T.B p.2 q.2 else 0) +
      (if p.1 = q.2 ∧ q.1 = p.2 then T.C p.2 q.2 else 0)

/-- The entries of the Choi matrix of a DOC map (proof of Lemma 1.2 of the written proof). -/
theorem choi_docMap_eq {d : ℕ} (T : DOCTriple d) :
    choi (docMap T) = (choiR T).map ((↑) : ℝ → ℂ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [choi, docMap, choiR, Matrix.of_apply, Matrix.map_apply, Matrix.single_apply]
  by_cases hkl : k = l
  · subst hkl
    by_cases hij : i = j
    · subst hij; simp
    · have : ∀ m, ¬ (i = m ∧ j = m) := fun m h => hij (h.1.trans h.2.symm)
      simp [this, hij]
  · simp only [hkl, ite_false]
    by_cases h1 : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hkl, Ne.symm hkl]
    · by_cases h2 : i = l ∧ j = k
      · obtain ⟨rfl, rfl⟩ := h2
        simp [hkl, Ne.symm hkl]
      · simp only [h1, h2, ite_false]
        have e1 : ¬ (k = i ∧ l = j) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
        have e2 : ¬ (l = i ∧ k = j) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
        simp

/-- The image in `ℂ` of a positive semidefinite real matrix is positive semidefinite; used to
pass from `choiR` to the Choi matrix. -/
theorem posSemidef_map_ofReal {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    (M.map ((↑) : ℝ → ℂ)).PosSemidef := by
  have hsym : ∀ i j, M j i = M i j := fun i j => by
    simpa using hM.1.apply i j
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp [conjTranspose_apply, hsym]
  · set a : n → ℝ := fun i => (x i).re
    set b : n → ℝ := fun i => (x i).im
    have ha := hM.dotProduct_mulVec_nonneg a
    have hb := hM.dotProduct_mulVec_nonneg b
    simp only [star_trivial] at ha hb
    have key : star x ⬝ᵥ (M.map ((↑) : ℝ → ℂ) *ᵥ x) =
        ((a ⬝ᵥ (M *ᵥ a) + b ⬝ᵥ (M *ᵥ b) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, Complex.ofReal_re,
          Pi.star_apply, Matrix.map_apply, ← Finset.sum_add_distrib, a, b]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp [Complex.mul_re, Complex.mul_im]
      · simp only [dotProduct, mulVec, Finset.mul_sum, Complex.im_sum, Complex.ofReal_im,
          Pi.star_apply, Matrix.map_apply]
        have h1 : ∀ i j, (star (x i) * ((M i j : ℂ) * x j)).im =
            M i j * (a i * b j) - M i j * (b i * a j) := by
          intro i j; simp [Complex.mul_re, Complex.mul_im, a, b]; ring
        simp only [h1, Finset.sum_sub_distrib]
        rw [Finset.sum_comm (f := fun i j => M i j * (b i * a j))]
        refine sub_eq_zero.mpr (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl
          fun j _ => ?_)
        rw [hsym]; ring
    rw [key]
    exact Complex.zero_le_real.mpr (add_nonneg ha hb)

/-- The quadratic form of a positive semidefinite real `2 × 2` matrix `[[a, c], [c, b]]` is
nonnegative (the `2 × 2` blocks in the proof of Lemma 1.2 of the written proof). -/
theorem two_by_two_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c ^ 2 ≤ a * b)
    (s t : ℝ) : 0 ≤ a * s ^ 2 + b * t ^ 2 + 2 * c * s * t := by
  rcases ha.eq_or_lt with rfl | ha'
  · have hc : c = 0 := by nlinarith [sq_nonneg c]
    subst hc; nlinarith [sq_nonneg t]
  · have : 0 ≤ a * (a * s ^ 2 + b * t ^ 2 + 2 * c * s * t) := by
      nlinarith [sq_nonneg (a * s + c * t), sq_nonneg t]
    by_contra hneg
    replace hneg := not_le.mp hneg
    nlinarith [mul_neg_of_pos_of_neg ha' hneg]

/-- `choiR T` applied to a vector (the direct-sum form in the proof of Lemma 1.2 of the written
proof). -/
theorem choiR_mulVec {d : ℕ} (T : DOCTriple d) (hdiag : ∀ i, T.B i i = T.A i i)
    (x : Fin d × Fin d → ℝ) (i k : Fin d) :
    (choiR T *ᵥ x) (i, k) =
      if i = k then ∑ l, T.B k l * x (l, l) else T.A k i * x (i, k) + T.C k i * x (k, i) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type]
  by_cases hik : i = k
  · subst hik
    have hpt : ∀ j l, choiR T (i, i) (j, l) = if j = l then T.B i l else 0 := by
      intro j l
      simp only [choiR, Matrix.of_apply]
      by_cases hl : i = l
      · subst hl
        by_cases hj : i = j
        · subst hj; simp [hdiag]
        · simp [hj, Ne.symm hj]
      · simp [hl]
    simp only [hpt, ite_true, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  · have hpt : ∀ j l, choiR T (i, k) (j, l) =
        (if j = i ∧ l = k then T.A k i else 0) + (if j = k ∧ l = i then T.C k i else 0) := by
      intro j l
      simp only [choiR, Matrix.of_apply]
      by_cases hl : k = l
      · subst hl
        by_cases hj : i = j
        · subst hj; simp [hik]
        · simp [hj, Ne.symm hj, Ne.symm hik]
      · by_cases hli : l = i
        · subst hli
          by_cases hj : j = k
          · subst hj; simp [hik, hl]
          · simp [hik, hl, hj]
        · simp [hik, hl, hli, Ne.symm hl, Ne.symm hli]
    simp only [hpt, hik, ite_false, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, ite_and]
    simp

/-- The positivity criterion of Lemma 1.2(a) of the written proof (with `c = 0`, the direction
used), for the real matrix `choiR T`. -/
theorem choiR_posSemidef {d : ℕ} (T : DOCTriple d) (hT : T.IsRealDOC)
    (hA : ∀ i j, 0 ≤ T.A i j) (hB : T.B.PosSemidef)
    (hC : ∀ i j, i ≠ j → T.C i j ^ 2 ≤ T.A i j * T.A j i) : (choiR T).PosSemidef := by
  obtain ⟨hBs, hCs, hdiag⟩ := hT
  have hBs' : ∀ i j, T.B j i = T.B i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hBs i) j
  have hCs' : ∀ i j, T.C j i = T.C i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hCs i) j
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext ⟨i, k⟩ ⟨j, l⟩
    simp only [conjTranspose_apply, star_trivial, choiR, Matrix.of_apply]
    by_cases hkl : l = k
    · subst hkl
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · simp only [hkl, Ne.symm hkl, ite_false]
      congr 1
      · by_cases h : j = l ∧ i = k
        · simp [h, hBs']
        · simp only [h, ite_false]
          simp
          exact fun h1 h2 => absurd ⟨h2, h1⟩ h
      · by_cases h : j = k ∧ i = l
        · simp [h, hCs']
        · simp only [h, ite_false]
          simp
          exact fun h1 h2 => absurd ⟨h2, h1⟩ h
  · simp only [star_trivial, dotProduct, Fintype.sum_prod_type,
      choiR_mulVec T (fun i => (hdiag i).1)]
    have hsplit : ∀ i k, x (i, k) * (if i = k then ∑ l, T.B k l * x (l, l)
          else T.A k i * x (i, k) + T.C k i * x (k, i)) =
        (if i = k then x (k, k) * ∑ l, T.B k l * x (l, l) else 0) +
          (if i = k then 0 else x (i, k) * (T.A k i * x (i, k) + T.C k i * x (k, i))) := by
      intro i k; by_cases h : i = k
      · subst h; simp
      · simp [h]
    simp only [hsplit, Finset.sum_add_distrib]
    set h : Fin d → Fin d → ℝ := fun i k =>
      if i = k then 0 else x (i, k) * (T.A k i * x (i, k) + T.C k i * x (k, i)) with hh
    have h1 : 0 ≤ ∑ i, ∑ k, (if i = k then x (k, k) * ∑ l, T.B k l * x (l, l) else 0) := by
      have := hB.dotProduct_mulVec_nonneg (fun l => x (l, l))
      simpa [dotProduct, mulVec, star_trivial, mul_comm] using this
    have h2 : 0 ≤ ∑ i, ∑ k, h i k := by
      have hsym : ∑ i, ∑ k, h i k = ∑ i, ∑ k, h k i := Finset.sum_comm
      have : 0 ≤ ∑ i, ∑ k, (h i k + h k i) := by
        refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_
        by_cases hik : i = k
        · simp [hh, hik]
        · have e : h i k + h k i = T.A k i * x (i, k) ^ 2 + T.A i k * x (k, i) ^ 2 +
              2 * T.C k i * x (i, k) * x (k, i) := by
            simp only [hh, hik, Ne.symm hik, ite_false, hCs' k i]; ring
          rw [e]
          exact two_by_two_nonneg (hA k i) (hA i k) (hC k i (Ne.symm hik)) _ _
      simp only [Finset.sum_add_distrib, ← hsym] at this
      linarith
    exact add_nonneg h1 h2

end ChoiFacts
end FactorWidthTwoPptChannelCompositions
