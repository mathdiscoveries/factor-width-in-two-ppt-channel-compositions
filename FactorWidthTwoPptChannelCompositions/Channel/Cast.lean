/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Channel.Entries
public import FactorWidthTwoPptChannelCompositions.Encoding.Defs
public import Mathlib.Tactic.Ring

/-! # The rational entries are the entries of the triples of Lemma 3.4

Correctness of steps 4–6 of the map of Theorem C in the written proof. The coordinates of
`Idx n m` are coded by `toCode`, and a number `u < 2 m n` is decoded by `decode` as in
`idxEquiv`. Cast to the reals, the rational column sums `cC` and sums `fC` are the column sums of
`Â` and the sums `f_j` of Lemma 3.4, and the rational entries `a1C`, `b1C`, `a2C`, `b2C` are the
entries of the two triples `finalOuter` and `finalInner` (with the filters `g`, `g'` given by
`gC`, `gpC`). -/
@[expose] public section
noncomputable section
namespace FactorWidthTwoPptChannelCompositions.Channel

open Matrix

variable (S : Seed)

/-- The code `(aux, a, i)` of a coordinate. -/
def toCode {n : ℕ} : Idx n S.m → Code S.m
  | .inl x => (false, x.1.val, x.2)
  | .inr x => (true, x.1.val, x.2)

/-- The block `a` of a coordinate `(a, i)` or `(a, i)'`. -/
def blk {n : ℕ} : Idx n S.m → Fin n
  | .inl x => x.1
  | .inr x => x.1

/-- The code of the coordinate numbered `u` by `idxEquiv n m`. -/
def decode (n u : ℕ) : Code S.m :=
  if u < n * S.m then (false, u / S.m, finOf S u)
  else (true, (u - n * S.m) / S.m, finOf S (u - n * S.m))

variable {S}

/-- Unfolding `toCode`; used by `simp`. -/
@[simp] theorem toCode_inl {n : ℕ} (a : Fin n) (i : Fin S.m) :
    toCode S (.inl (a, i)) = (false, a.val, i) := rfl
/-- Unfolding `toCode`; used by `simp`. -/
@[simp] theorem toCode_inr {n : ℕ} (a : Fin n) (i : Fin S.m) :
    toCode S (.inr (a, i)) = (true, a.val, i) := rfl
/-- Unfolding `blk`; used by `simp`. -/
@[simp] theorem blk_inl {n : ℕ} (a : Fin n) (i : Fin S.m) : blk S (.inl (a, i)) = a := rfl
@[simp] theorem blk_inr {n : ℕ} (a : Fin n) (i : Fin S.m) : blk S (.inr (a, i)) = a := rfl

/-- Needed to compare the diagonal terms of the entries. -/
theorem toCode_injective {n : ℕ} : Function.Injective (toCode S (n := n)) := by
  intro x y h
  rcases x with ⟨a, i⟩ | ⟨a, i⟩ <;> rcases y with ⟨b, j⟩ | ⟨b, j⟩ <;>
    simp [toCode, Prod.ext_iff, Fin.val_inj] at h ⊢ <;> exact h

/-- Needed to compare the diagonal terms of the entries. -/
theorem toCode_eq_iff {n : ℕ} (x y : Idx n S.m) : toCode S x = toCode S y ↔ x = y :=
  toCode_injective.eq_iff

/-- Decoding the number of a coordinate gives its code. -/
theorem decode_idxEquiv {n : ℕ} (x : Idx n S.m) : decode S n (idxEquiv n S.m x) = toCode S x := by
  have hm : 0 < S.m := by have := S.three_le; omega
  rcases x with ⟨a, i⟩ | ⟨a, i⟩
  · have hv : ((idxEquiv n S.m (.inl (a, i))) : ℕ) = i + S.m * a := by
      simp [idxEquiv, finProdFinEquiv]
    have hlt : i.val + S.m * a.val < n * S.m := by
      have := a.2; have := i.2; nlinarith
    simp only [decode, hv, hlt, ↓reduceIte, toCode, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt i.2, zero_add]
    · ext; simp [finOf, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
  · have hv : ((idxEquiv n S.m (.inr (a, i))) : ℕ) = n * S.m + (i + S.m * a) := by
      simp [idxEquiv, finProdFinEquiv]; omega
    simp only [decode, hv, toCode, Nat.add_sub_cancel_left,
      show ¬ n * S.m + (i.val + S.m * a.val) < n * S.m by omega, ↓reduceIte, Prod.mk.injEq,
      true_and]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt i.2, zero_add]
    · ext; simp [finOf, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]

/-- The numbering of step 6 of the map of Theorem C (`idxEquiv`). -/
theorem decode_eq {n : ℕ} (u : Fin (2 * S.m * n)) :
    decode S n u = toCode S ((idxEquiv n S.m).symm u) := by
  conv_lhs => rw [← (idxEquiv n S.m).apply_symm_apply u]
  exact decode_idxEquiv _

/-- A sum over the coordinates `(a, i)` of `Fin n × Fin m` of a function that equals `F i` in
block `b` and `G i` in the other blocks; used for the column sums and the sums `f_j`. -/
theorem sum_blocks {n m : ℕ} (b : Fin n) (H : Fin n × Fin m → ℝ) (F G : Fin m → ℝ)
    (h1 : ∀ i, H (b, i) = F i) (h2 : ∀ a i, a ≠ b → H (a, i) = G i) :
    ∑ x, H x = ∑ i, F i + ((n : ℝ) - 1) * ∑ i, G i := by
  have e : ∀ x : Fin n × Fin m, H x = (∑ i, G i) * 0 + G x.2 +
      (if x.1 = b then F x.2 - G x.2 else 0) := by
    rintro ⟨a, i⟩
    by_cases h : a = b
    · subst h; simp [h1]
    · simp [h2 a i h, h]
  rw [Finset.sum_congr rfl fun x _ => e x, Fintype.sum_prod_type]
  simp only [mul_zero, zero_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_comm (f := fun x y => if x = b then F y - G y else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_sub_distrib]
  ring

/-! ## The matrices of Section 3.1 -/

variable {n : ℕ} (t s ν α' : ℚ) (κ : ℕ) (XQ : Fin n → Fin n → ℚ)

/-- The rational matrix `X̄` as a real matrix. -/
def xbR : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => (XQ a b : ℝ)

/-- The entries of `Â` (Section 3.1 of the written proof). -/
theorem encA_eq (x y : Idx n S.m) :
    encA S n t s x y = (ahC S t s (toCode S x) (toCode S y) : ℝ) := by
  rcases x with ⟨a, i⟩ | ⟨a, i⟩ <;> rcases y with ⟨b, j⟩ | ⟨b, j⟩ <;>
    simp only [toCode_inl, toCode_inr] <;>
    simp [encA, ahC, tpow, Fin.val_inj, Matrix.one_apply, Prod.ext_iff] <;>
    split_ifs <;> simp

/-- The entries of `L̂` (Section 3.1 of the written proof). -/
theorem encL_eq (x y : Idx n S.m) :
    encL S n s x y = (lhC S s (toCode S x) (toCode S y) : ℝ) := by
  rcases x with ⟨a, i⟩ | ⟨a, i⟩ <;> rcases y with ⟨b, j⟩ | ⟨b, j⟩ <;>
    simp only [toCode_inl, toCode_inr] <;>
    simp [encL, lhC, lQ, Seed.Lmat, Fin.val_inj, Matrix.one_apply, Prod.ext_iff] <;>
    split_ifs <;> simp

/-- The entries of `P(t)` (Section 3.1 of the written proof). -/
theorem pQ_eq (i j : Fin S.m) : S.P t i j = (pQ S t i j : ℝ) := by
  simp [Seed.P, Seed.At, Seed.D, pQ, tpow, dQ, Matrix.mul_apply]

/-- The entries of `D̂` (Section 3.1 of the written proof). -/
theorem encD_eq (x y : Idx n S.m) :
    encD S n (xbR XQ) t α' s κ x y =
      (dhC S t s α' n κ (XQ (blk S x) (blk S x)) (toCode S x) (toCode S y) : ℝ) := by
  rcases x with ⟨a, i⟩ | ⟨a, i⟩ <;> rcases y with ⟨b, j⟩ | ⟨b, j⟩ <;>
    simp only [toCode_inl, toCode_inr, blk_inl, blk_inr] <;>
    simp [encD, encR, dhC, rQ, dQ, Seed.D, xbR, pQ_eq, Fin.val_inj, Matrix.one_apply,
      Prod.ext_iff] <;>
    split_ifs <;> simp

/-- The entries of `Ê` (Section 3.1 of the written proof). -/
theorem encE_eq (x y : Idx n S.m) :
    encE S n (xbR XQ) s x y =
      (ehC S s (XQ (blk S x) (blk S y)) (toCode S x) (toCode S y) : ℝ) := by
  rcases x with ⟨a, i⟩ | ⟨a, i⟩ <;> rcases y with ⟨b, j⟩ | ⟨b, j⟩ <;>
    simp only [toCode_inl, toCode_inr, blk_inl, blk_inr] <;>
    simp [encE, ehC, xbR, Fin.val_inj, Matrix.one_apply, Prod.ext_iff] <;>
    split_ifs <;> simp

/-! ## Column sums, filters and the sums `f_j` -/

variable (S n) in
/-- The filter `g` as a real function on the coordinates. -/
def gR : Idx n S.m → ℝ := fun x => (gC S t s ν n (toCode S x) : ℝ)

variable (S n) in
/-- The filter `g'` as a real function on the coordinates. -/
def gpR : Idx n S.m → ℝ :=
  fun x => (gpC S t s ν α' n κ (XQ (blk S x) (blk S x)) (toCode S x) : ℝ)

/-- The column sums of `Â` (Section 5 of the written proof). -/
theorem colSum_encA_eq (y : Idx n S.m) :
    colSum (encA S n t s) y = (cC S t s n (toCode S y) : ℝ) := by
  unfold colSum
  rw [Fintype.sum_sum_type]
  rcases y with ⟨b, j⟩ | ⟨b, j⟩ <;> simp only [toCode_inl, toCode_inr]
  · simp only [encA, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
      Matrix.zero_apply, of_apply]
    rw [sum_blocks b _ (fun i => (t : ℝ) ^ S.a i j)
      (fun i => if i = S.p ∧ j = S.p then (s : ℝ) else 0) (fun i => by simp)
      (fun a i h => by simp [h])]
    simp [cC, cMain, tpow]
    left; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  · simp [encA, Matrix.one_apply, cC]
    norm_num

/-- The sums `f_j` of Lemma 3.4 for `D̂` and the filter `g`. -/
theorem fVec_encD_eq (y : Idx n S.m) :
    fVec (encD S n (xbR XQ) t α' s κ) (gR S n t s ν) y =
      (fC S t s ν α' n κ (XQ (blk S y) (blk S y)) (toCode S y) : ℝ) := by
  unfold fVec
  rw [Fintype.sum_sum_type]
  rcases y with ⟨b, j⟩ | ⟨b, j⟩ <;> simp only [toCode_inl, toCode_inr, blk_inl, blk_inr]
  · simp only [encD, fromBlocks_apply₁₁, fromBlocks_apply₂₁, of_apply]
    rw [sum_blocks b _ (fun i => ((gMain S t s ν n i : ℚ) : ℝ)⁻¹ ^ 2 * S.D i j)
      (fun i => ((gMain S t s ν n i : ℚ) : ℝ)⁻¹ ^ 2 * (if i = S.p ∧ j = S.p then (s : ℝ) else 0))
      (fun i => by simp [gR, gC]) (fun a i h => by simp [gR, gC, h])]
    rw [sum_blocks b _ (fun i => ((gAux ν : ℚ) : ℝ)⁻¹ ^ 2 * (rQ S t s α' n κ (XQ b b) i j : ℝ))
      (fun _ => 0) (fun i => by simp [gR, gC, encR, rQ, xbR, pQ_eq]; split_ifs <;> simp)
      (fun a i h => by simp [gR, gC, encR, h])]
    simp [fC, fMain, dQ, Seed.D, mul_ite]
    left; exact Finset.sum_congr rfl fun i _ => by split_ifs with h <;> simp [h]
  · simp [encD, Matrix.one_apply, fC, fAux, gR, gC]

/-! ## The entries of the two channel triples -/

/-- The entries of `A₁` (Lemma 3.4). -/
theorem finalOuter_A_eq (x y : Idx n S.m) :
    (finalOuter S n t s (gR S n t s ν) ν).A (idxEquiv n S.m x) (idxEquiv n S.m y) =
      (a1C S t s ν n (toCode S x) (toCode S y) : ℝ) := by
  simp only [finalOuter, mixDelta, outerBase, Matrix.add_apply, Matrix.smul_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.mul_diagonal, Matrix.diagonal_apply,
    Matrix.of_apply, smul_eq_mul, mul_one, encA_eq, colSum_encA_eq, a1C, gR, toCode_eq_iff]
  split_ifs with h
  · subst h; push_cast; ring
  · push_cast; ring

/-- The entries of `B₁` (Lemma 3.4). -/
theorem finalOuter_B_eq (x y : Idx n S.m) :
    (finalOuter S n t s (gR S n t s ν) ν).B (idxEquiv n S.m x) (idxEquiv n S.m y) =
      (b1C S t s ν n (toCode S x) (toCode S y) : ℝ) := by
  simp only [finalOuter, mixDelta, outerBase, Matrix.add_apply, Matrix.smul_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.diagonal_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq, smul_eq_mul, encL_eq,
    colSum_encA_eq, b1C, gR,
    toCode_eq_iff]
  split_ifs with h
  · subst h; push_cast; ring
  · push_cast; ring

/-- The entries of `A₂` (Lemma 3.4). -/
theorem finalInner_A_eq (x y : Idx n S.m) :
    (finalInner S n (xbR XQ) t α' s κ (gR S n t s ν) (gpR S n t s ν α' κ XQ) ν).A
        (idxEquiv n S.m x) (idxEquiv n S.m y) =
      (a2C S t s ν α' n κ (XQ (blk S x) (blk S x)) (XQ (blk S y) (blk S y))
        (toCode S x) (toCode S y) : ℝ) := by
  simp only [finalInner, mixDelta, innerBase, Matrix.add_apply, Matrix.smul_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.diagonal_apply, Matrix.of_apply, smul_eq_mul, mul_one, encD_eq, fVec_encD_eq, a2C,
    gR, gpR, toCode_eq_iff]
  split_ifs with h
  · subst h; push_cast; ring
  · push_cast; ring

/-- The entries of `B₂` (Lemma 3.4). -/
theorem finalInner_B_eq (x y : Idx n S.m) :
    (finalInner S n (xbR XQ) t α' s κ (gR S n t s ν) (gpR S n t s ν α' κ XQ) ν).B
        (idxEquiv n S.m x) (idxEquiv n S.m y) =
      (b2C S t s ν α' n κ (XQ (blk S x) (blk S x)) (XQ (blk S y) (blk S y))
        (XQ (blk S x) (blk S y)) (toCode S x) (toCode S y) : ℝ) := by
  simp only [finalInner, mixDelta, innerBase, Matrix.add_apply, Matrix.smul_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.diagonal_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq, smul_eq_mul, encE_eq,
    fVec_encD_eq, b2C, gR, gpR,
    toCode_eq_iff]
  split_ifs with h
  · subst h; push_cast; ring
  · push_cast; ring

end FactorWidthTwoPptChannelCompositions.Channel
