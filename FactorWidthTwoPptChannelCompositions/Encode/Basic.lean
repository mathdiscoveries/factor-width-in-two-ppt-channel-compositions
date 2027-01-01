/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Cones
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! # General facts for the encoding

Facts over any finite index type used in Sections 3.1–3.2 of the written proof: a symmetric
matrix whose diagonal dominates the absolute values of the rest of its row is in `FW_2`
(the splitting in the proof of Lemma 3.2(a)); a positive definite real matrix `M` satisfies
`c x_p² ≤ xᵀ M x` for some `c > 0`; the off-diagonal bound `2 |X_ab| ≤ X_aa + X_bb` of a
positive semidefinite matrix; and finite sums of atoms `a(x, y)` with real `x`, `y` lie in the TCP
cone of the largest width of an atom. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Encode

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bookkeeping for the double sums in the proof of `GInTCP_real_atoms`. -/
private lemma sum_sum_ite1 (x y : ι) (f : ι → ι → ℝ) :
    ∑ i, ∑ j, (if x = i ∧ y = i then f i j else 0) = if x = y then ∑ j, f x j else 0 := by
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  by_cases h : x = y <;> simp [h, eq_comm]

/-- Bookkeeping for the double sums in the proof of `GInTCP_real_atoms`. -/
private lemma sum_sum_ite2 (x y : ι) (f : ι → ι → ℝ) :
    ∑ i, ∑ j, (if x = i ∧ y = j then f i j else 0) = f x y := by
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_irrel]

/-- Bookkeeping for the double sums in the proof of `GInTCP_real_atoms`. -/
private lemma sum_sum_ite3 (x y : ι) (f : ι → ι → ℝ) :
    ∑ i, ∑ j, (if x = j ∧ y = i then f i j else 0) = f y x := by
  simp [ite_and, Finset.sum_ite_eq]

/-- Bookkeeping for the double sums in the proof of `GInTCP_real_atoms`. -/
private lemma sum_sum_ite4 (x y : ι) (f : ι → ι → ℝ) :
    ∑ i, ∑ j, (if x = j ∧ y = j then f i j else 0) = if x = y then ∑ i, f i x else 0 := by
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  by_cases h : x = y <;> simp [h, eq_comm]

/-- The splitting of a diagonally dominant matrix in the proof of Lemma 3.2(a). -/
theorem sdd_mem_GFW (Z : Matrix ι ι ℝ) (hs : ∀ i j, Z j i = Z i j)
    (hd : ∀ i, ∑ j, |Z i j| ≤ 2 * Z i i) : Z ∈ GFW ι 2 := by
  set σ : ι → ι → ℝ := fun i j => Z i j / |Z i j| with hσ
  set w : ι → ι → ι → ℝ := fun i j x => (if x = i then 1 else 0) + if x = j then σ i j else 0
    with hw
  set c : ι → ι → ℝ := fun i j => if i = j then 0 else |Z i j| / 2 with hc
  have hc0 : ∀ i j, 0 ≤ c i j := fun i j => by
    simp only [hc]; split_ifs <;> positivity
  have hcσ : ∀ i j, c i j * σ i j = if i = j then 0 else Z i j / 2 := fun i j => by
    simp only [hc, hσ]; split_ifs with h
    · simp
    · rcases eq_or_ne (Z i j) 0 with h0 | h0
      · simp [h0]
      · have : |Z i j| ≠ 0 := abs_ne_zero.mpr h0
        field_simp
  have hcσσ : ∀ i j, c i j * (σ i j * σ i j) = c i j := fun i j => by
    simp only [hc, hσ]; split_ifs with h
    · simp
    · rcases eq_or_ne (Z i j) 0 with h0 | h0
      · simp [h0]
      · have : |Z i j| ≠ 0 := abs_ne_zero.mpr h0
        field_simp
        exact (sq_abs _).symm
  have hcii : ∀ i, c i i = 0 := fun i => by simp [hc]
  set D : ι → ℝ := fun i => Z i i - ∑ j, c i j - ∑ j, c j i with hD
  have hDnn : ∀ i, 0 ≤ D i := fun i => by
    have h1 : ∑ j, c i j ≤ (∑ j, |Z i j|) / 2 - |Z i i| / 2 := by
      have hci : ∀ j, c i j = |Z i j| / 2 - if i = j then |Z i i| / 2 else 0 := fun j => by
        simp only [hc]; split_ifs with h
        · subst h; ring
        · ring
      rw [Finset.sum_congr rfl fun j _ => hci j, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _), Finset.sum_div]
    have h2 : ∑ j, c j i ≤ (∑ j, |Z i j|) / 2 - |Z i i| / 2 := by
      refine le_trans (le_of_eq ?_) h1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hc, hs i j, eq_comm]
    have h3 := hd i
    have h5 : |Z i i| ≤ ∑ j, |Z i j| :=
      Finset.single_le_sum (f := fun j => |Z i j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h4 : 0 ≤ Z i i := by have := abs_nonneg (Z i i); linarith
    simp only [hD]
    rw [abs_of_nonneg h4] at h1 h2
    linarith
  have hZ : Z = (∑ i, ∑ j, c i j • vecMulVec (w i j) (w i j)) + diagonal D := by
    ext x y
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, hw,
      smul_eq_mul, diagonal_apply]
    have e1 : ∀ i j, c i j * (((if x = i then (1 : ℝ) else 0) + if x = j then σ i j else 0) *
        ((if y = i then 1 else 0) + if y = j then σ i j else 0)) =
        (if x = i ∧ y = i then c i j else 0) + (if x = i ∧ y = j then c i j * σ i j else 0) +
        (if x = j ∧ y = i then c i j * σ i j else 0) +
        (if x = j ∧ y = j then c i j else 0) := by
      intro i j
      split_ifs <;> (try subst_vars) <;>
        first | ring1 | linear_combination hcσσ _ _ | (simp [hcii]; done) | (exfalso; tauto)
    simp only [e1, Finset.sum_add_distrib, sum_sum_ite1, sum_sum_ite2, sum_sum_ite3,
      sum_sum_ite4]
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true, hcσ, hD, hcii]
      ring
    · simp only [hxy, ite_false, hcσ, if_neg hxy, if_neg (Ne.symm hxy)]
      rw [hs x y]; ring
  rw [hZ]
  refine GFW_add_mem (GFW_sum_mem _ _ fun i _ => GFW_sum_mem _ _ fun j _ =>
    GFW_smul_mem (GFW_vecMulVec _ ?_) (hc0 i j)) (GFW_mono (by norm_num) (GFW_diagonal _ hDnn))
  calc (Finset.univ.filter fun x => w i j x ≠ 0).card ≤ ({i, j} : Finset ι).card := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra h
        push_neg at h
        simp [h.1, h.2] at hx
    _ ≤ 2 := Finset.card_le_two

/-- A positive definite matrix dominates a small multiple of `e_p e_pᵀ`; this gives the constant
`c_E` of Section 3.1 for the coordinate `p` (in place of `λ_min(E)`). -/
theorem exists_quad_margin (M : Matrix ι ι ℝ) (hM : M.PosDef) (p : ι) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ι → ℝ, c * x p ^ 2 ≤ x ⬝ᵥ M *ᵥ x := by
  set w : ι → ℝ := M⁻¹ *ᵥ Pi.single p 1 with hw
  have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMw : ∀ x : ι → ℝ, x ⬝ᵥ M *ᵥ w = x p := fun x => by
    rw [hw, mulVec_mulVec, mul_nonsing_inv M hunit, one_mulVec, dotProduct_single, mul_one]
  have hβ : 0 ≤ w ⬝ᵥ M *ᵥ w := by
    simpa using hM.posSemidef.dotProduct_mulVec_nonneg w
  refine ⟨1 / (w ⬝ᵥ M *ᵥ w + 1), by positivity, fun x => ?_⟩
  have hcs := hM.star_dotProduct_mulVec_mul_le x w
  simp only [star_trivial, hMw] at hcs
  have hx : 0 ≤ x ⬝ᵥ M *ᵥ x := by simpa using hM.posSemidef.dotProduct_mulVec_nonneg x
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have hww := hMw w
  rw [hww] at hβ ⊢
  nlinarith

/-- Positive semidefiniteness from a margin at the coordinate `p`; used for the diagonal blocks
in the proof of Lemma 3.2(a). -/
theorem posSemidef_sub_single (M : Matrix ι ι ℝ) (hMs : ∀ i j, M j i = M i j) (p : ι) {c r : ℝ}
    (hc : ∀ x : ι → ℝ, c * x p ^ 2 ≤ x ⬝ᵥ M *ᵥ x) (hr : r ≤ c) :
    (M - diagonal (Pi.single p r)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine IsHermitian.ext fun i j => ?_
    simp only [star_trivial, Matrix.sub_apply, diagonal_apply, hMs i j]
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  · have h1 := hc x
    have h2 : x ⬝ᵥ diagonal (Pi.single p r) *ᵥ x = r * x p ^ 2 := by
      simp only [dotProduct, mulVec_diagonal, Pi.single_apply]
      rw [Finset.sum_eq_single p (fun b _ hb => by simp [hb]) (by simp)]
      simp; ring
    have h3 : c * x p ^ 2 ≥ r * x p ^ 2 := by nlinarith [sq_nonneg (x p)]
    simp only [star_trivial, sub_mulVec, dotProduct_sub, h2]
    linarith

/-- The bound `2 |X_ab| ≤ X_aa + X_bb` for a positive semidefinite `X`, used for `|X̄_ab| ≤ 1` in
Lemma 3.1(a) and for the atoms of type 2 in Lemma 3.2(b). -/
theorem two_abs_le_of_posSemidef {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (a b : ι) :
    2 * |X a b| ≤ X a a + X b b := by
  have hs : X b a = X a b := by simpa using hX.1.apply a b
  have h1 := hX.dotProduct_mulVec_nonneg (Pi.single a 1 + Pi.single b 1)
  have h2 := hX.dotProduct_mulVec_nonneg (Pi.single a 1 - Pi.single b 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct, mulVec_single_one, single_one_dotProduct] at h1 h2
  simp only [col_apply, transpose_apply] at h1 h2
  rcases abs_cases (X a b) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

/-- Finite sums of atoms `a(x, y)` with real `x`, `y`, as used in Lemma 3.2(b). -/
theorem GInTCP_real_atoms {σ : Type*} [Fintype σ] (k : ℕ) (x y : σ → ι → ℝ)
    (hk : ∀ s, (Finset.univ.filter fun i => x s i ≠ 0 ∨ y s i ≠ 0).card ≤ k) :
    GInTCP k (Matrix.of fun i j => ∑ s, x s i ^ 2 * y s j ^ 2)
      (Matrix.of fun i j => ∑ s, x s i * y s i * (x s j * y s j))
      (Matrix.of fun i j => ∑ s, x s i * y s i * (x s j * y s j)) := by
  set e := Fintype.equivFin σ
  refine ⟨Fintype.card σ, fun s i => (x (e.symm s) i : ℂ), fun s i => (y (e.symm s) i : ℂ),
    fun s => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · simpa only [ne_eq, Complex.ofReal_eq_zero] using hk (e.symm s)
  · simp only [of_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (Equiv.sum_comp e.symm (fun s => x s i ^ 2 * y s j ^ 2)).symm
  · simp only [of_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.star_def, map_mul,
      Complex.conj_ofReal]
    exact (Equiv.sum_comp e.symm (fun s => (x s i : ℂ) * y s i * (x s j * y s j))).symm
  · simp only [of_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.star_def, map_mul,
      Complex.conj_ofReal]
    exact (Equiv.sum_comp e.symm (fun s => (x s i : ℂ) * y s i * (x s j * y s j))).symm

end FactorWidthTwoPptChannelCompositions.Encode
