/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Encode.SeedFacts
public import FactorWidthTwoPptChannelCompositions.Encoding.Extract

/-! # The product of the two unnormalized triples

Lemma 3.1(b) of the written proof: the entries of the population `P̂ = Â D̂` that are used later
(the diagonal, the entries inside one block, and the entries between distinct blocks), and the
coherence `V̂ = V_main ⊕ I`: it has the diagonal of `P̂` and the entries `2 L̂_uv Ê_uv` off the
diagonal. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Encode

open Matrix

variable (S : Seed) {n : ℕ} (Xb : Matrix (Fin n) (Fin n) ℝ) (t α' s : ℝ) (κ : ℕ)

/-- The main block `A'` of `Â`. -/
noncomputable def mainA : Matrix (Fin n × Fin S.m) (Fin n × Fin S.m) ℝ :=
  Matrix.of fun x y => if x.1 = y.1 then t ^ S.a x.2 y.2
    else if x.2 = S.p ∧ y.2 = S.p then s else 0

/-- The main block `D'` of `D̂`. -/
noncomputable def mainD : Matrix (Fin n × Fin S.m) (Fin n × Fin S.m) ℝ :=
  Matrix.of fun x y => if x.1 = y.1 then S.D x.2 y.2
    else if x.2 = S.p ∧ y.2 = S.p then s else 0

/-- The coherence `V̂ = V_main ⊕ I` of the product (Lemma 3.1(b)), with `γ = 2 s²`. -/
noncomputable def encV : Matrix (Idx n S.m) (Idx n S.m) ℝ :=
  Matrix.fromBlocks (vMain S n Xb α' (2 * s ^ 2)) 0 0 1

/-- Block form of `Â` (Section 3.1). -/
theorem encA_eq : encA S n t s = Matrix.fromBlocks (mainA S t s) 1 0 1 := rfl

/-- Block form of `D̂` (Section 3.1). -/
theorem encD_eq : encD S n Xb t α' s κ =
    Matrix.fromBlocks (mainD S s) 0 (encR S n Xb t α' s κ) 1 := rfl

/-- The block form `P̂ = [[A'D' + R, I], [R, I]]` of Lemma 3.1(b). -/
theorem encP_eq : encA S n t s * encD S n Xb t α' s κ =
    Matrix.fromBlocks (mainA S t s * mainD S s + encR S n Xb t α' s κ) 1
      (encR S n Xb t α' s κ) 1 := by
  rw [encA_eq, encD_eq, fromBlocks_multiply]
  simp

/-- Lemma 3.1(b)(i),(ii): `(A'D')` inside one block. -/
theorem mainAD_same (a : Fin n) (i j : Fin S.m) :
    (mainA S t s * mainD S s : Matrix (Fin n × Fin S.m) (Fin n × Fin S.m) ℝ) (a, i) (a, j) =
      S.P t i j + if i = S.p ∧ j = S.p then ((n : ℝ) - 1) * s ^ 2 else 0 := by
  rw [mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_add_sum_compl a]
  have h1 : ∑ z, mainA S t s (a, i) (a, z) * mainD S s (a, z) (a, j) = S.P t i j := by
    simp [mainA, mainD, Seed.P, Seed.At, mul_apply]
  have h2 : ∀ c ∈ ({a}ᶜ : Finset (Fin n)), ∑ z, mainA S t s (a, i) (c, z) *
      mainD S s (c, z) (a, j) = if i = S.p ∧ j = S.p then s ^ 2 else 0 := fun c hc => by
    have hc' : a ≠ c := fun h => by simp [h] at hc
    simp only [mainA, mainD, of_apply, if_neg hc', if_neg (Ne.symm hc')]
    by_cases hi : i = S.p <;> by_cases hj : j = S.p <;> simp [hi, hj, ite_and, sq]
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_compl, Finset.card_singleton,
    Fintype.card_fin, nsmul_eq_mul]
  have hn : 1 ≤ n := Fin.pos a
  split_ifs
  · push_cast [hn]; ring
  · simp

/-- Lemma 3.1(b)(iii): `(A'D')` between distinct blocks, away from `((a, p), (b, p))`. -/
theorem mainAD_diff {a b : Fin n} (hab : a ≠ b) (i j : Fin S.m) (hij : ¬ (i = S.p ∧ j = S.p)) :
    (mainA S t s * mainD S s : Matrix (Fin n × Fin S.m) (Fin n × Fin S.m) ℝ) (a, i) (b, j) =
      (if j = S.p then s * t ^ S.a i S.p else 0) + if i = S.p then s * S.D S.p j else 0 := by
  rw [mul_apply, Fintype.sum_prod_type]
  have h : ∀ c, ∑ z, mainA S t s (a, i) (c, z) * mainD S s (c, z) (b, j) =
      (if c = a then (if j = S.p then s * t ^ S.a i S.p else 0) else 0) +
        (if c = b then (if i = S.p then s * S.D S.p j else 0) else 0) := fun c => by
    by_cases hca : c = a
    · subst hca
      simp only [mainA, mainD, of_apply, ite_true, if_neg hab, if_neg (Ne.symm hab), ite_false,
        add_zero]
      by_cases hj : j = S.p
      · simp [hj, ite_and, mul_comm]
      · simp [hj]
    · by_cases hcb : c = b
      · subst hcb
        simp only [mainA, mainD, of_apply, ite_true, if_neg (Ne.symm hca), if_neg hca,
          ite_false, zero_add]
        by_cases hi : i = S.p
        · simp [hi, ite_and]
        · simp [hi]
      · simp only [mainA, mainD, of_apply, if_neg (Ne.symm hca), if_neg hcb, if_neg hca,
          ite_false, add_zero]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hz : z = S.p
        · subst hz; by_cases hi : i = S.p
          · subst hi; simp only [true_and] at hij; simp [hij]
          · simp [hi]
        · simp [hz]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Lemma 3.1(a): the main block of `Â` is entrywise nonnegative. -/
theorem mainA_nonneg (ht : 0 < t) (hs : 0 ≤ s) (x y : Fin n × Fin S.m) :
    0 ≤ mainA S t s x y := by
  simp only [mainA, of_apply]
  split_ifs
  · exact (zpow_pos ht _).le
  · exact hs
  · exact le_rfl

/-- Lemma 3.1(a): the main block of `D̂` is entrywise nonnegative. -/
theorem mainD_nonneg (hs : 0 ≤ s) (x y : Fin n × Fin S.m) : 0 ≤ mainD S s x y := by
  simp only [mainD, of_apply]
  split_ifs
  · exact D_nonneg S _ _
  · exact hs
  · exact le_rfl

/-- Lemma 3.1(b)(iii): the entry at `((a, p), (b, p))` is at least `s`. -/
theorem mainAD_pp_ge (ht : 0 < t) (hs : 0 ≤ s) {a b : Fin n} (hab : a ≠ b) :
    s ≤ (mainA S t s * mainD S s : Matrix (Fin n × Fin S.m) (Fin n × Fin S.m) ℝ)
      (a, S.p) (b, S.p) := by
  rw [mul_apply]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun y => mainA S t s (a, S.p) y *
    mainD S s y (b, S.p)) (fun y _ => mul_nonneg (mainA_nonneg S t s ht hs _ _)
      (mainD_nonneg S s hs _ _)) (Finset.mem_univ (a, S.p)))
  simp [mainA, mainD, hab, a_self]

/-- Lemma 3.1(b)(ii): `V̂` and `P̂` have the same diagonal. -/
theorem encV_diag (x : Idx n S.m) :
    encV S Xb α' s x x = (encA S n t s * encD S n Xb t α' s κ) x x := by
  rw [encP_eq]
  rcases x with ⟨a, i⟩ | ⟨a, i⟩
  · simp only [encV, fromBlocks_apply₁₁, Matrix.add_apply, mainAD_same, encR, of_apply,
      ite_true, vMain, seedV, P_diag, Matrix.smul_apply, one_apply, smul_eq_mul, mul_one,
      and_self]
    split_ifs <;> ring
  · simp [encV]

/-- Lemma 3.1(b): off the diagonal, `V̂_uv = 2 L̂_uv Ê_uv`. -/
theorem encV_off (x y : Idx n S.m) (hxy : x ≠ y) :
    encV S Xb α' s x y = 2 * encL S n s x y * encE S n Xb s x y := by
  rcases x with ⟨a, i⟩ | ⟨a, i⟩ <;> rcases y with ⟨b, j⟩ | ⟨b, j⟩
  · simp only [encV, encL, encE, fromBlocks_apply₁₁, of_apply, vMain, seedV,
      Matrix.add_apply, Matrix.smul_apply, one_apply, smul_eq_mul, Seed.Lmat]
    by_cases hab : a = b
    · subst hab
      have hij : i ≠ j := fun h => hxy (by rw [h])
      have : ¬ (i = S.p ∧ j = S.p) := fun h => hij (h.1.trans h.2.symm)
      simp only [ite_true, if_neg hij, if_neg this, mul_zero, add_zero]
    · simp only [if_neg hab, zero_add]
      split_ifs <;> ring
  · simp [encV, encL]
  · simp [encV, encL]
  · have : (a, i) ≠ (b, j) := fun h => hxy (by rw [h])
    simp [encV, encL, encE, one_apply, this]

end FactorWidthTwoPptChannelCompositions.Encode
