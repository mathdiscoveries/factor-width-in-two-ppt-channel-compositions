/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Encode.Product
public import FactorWidthTwoPptChannelCompositions.Encode.Normalize

/-! # The unnormalized triples are PPT, with coherences in `FW_m`

Lemma 3.1(a) and Lemma 3.2(a) of the written proof. Let `X̄` be positive semidefinite of order `n`
with diagonal entries at most `1`, `t > 0`, `s ≥ 0`, `α' ≥ 0`, `κ` a natural number, and `c_E` a
real number with `c_E x_p² ≤ xᵀ E x` for all real `x`. If `(n - 1) s ≤ δ`, `(n - 1) s ≤ c_E`,
`2 (n - 1) s² ≤ c_E` and `(n - 1) s² ≤ α'`, which the choice of `c₀` guarantees, then `L̂`, `Ê` and
`V̂` lie in `FW_m`, and `(Â, L̂, L̂)` and `(D̂, Ê, Ê)` are real PPT triples. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Encode

open Matrix

variable (S : Seed) {n : ℕ}

/-- Entries of a positive semidefinite matrix with diagonal at most `1` (Lemma 3.1(a)). -/
theorem abs_le_one_of_psd {Xb : Matrix (Fin n) (Fin n) ℝ} (hX : Xb.PosSemidef)
    (hX1 : ∀ a, Xb a a ≤ 1) (a b : Fin n) : |Xb a b| ≤ 1 := by
  have := two_abs_le_of_posSemidef hX a b
  linarith [hX1 a, hX1 b]

/-- Symmetry of a real positive semidefinite matrix (Lemma 3.1(a)). -/
theorem psd_symm {Xb : Matrix (Fin n) (Fin n) ℝ} (hX : Xb.PosSemidef) (a b : Fin n) :
    Xb b a = Xb a b := by simpa using hX.1.apply a b

/-- Off-diagonal row sums of `X̄`, used for the diagonal dominance in Lemma 3.1(a). -/
theorem sum_erase_abs_le {Xb : Matrix (Fin n) (Fin n) ℝ} (hX : Xb.PosSemidef)
    (hX1 : ∀ a, Xb a a ≤ 1) (c : ℝ) (a : Fin n) :
    ∑ b ∈ Finset.univ.erase a, |c * Xb a b| ≤ ((n : ℝ) - 1) * |c| := by
  calc ∑ b ∈ Finset.univ.erase a, |c * Xb a b| ≤ ∑ b ∈ Finset.univ.erase a, |c| := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul]
        have := abs_le_one_of_psd hX hX1 a b
        nlinarith [abs_nonneg c]
    _ = ((n : ℝ) - 1) * |c| := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hn : 1 ≤ n := Fin.pos a
        push_cast [hn]; ring

/-- Lemma 3.2(a) of the written proof for `L̂`. -/
theorem encL_mem {s : ℝ} (hs : 0 ≤ s) (hsL : ((n : ℝ) - 1) * s ≤ S.δ) :
    encL S n s ∈ GFW (Idx n S.m) S.m := by
  refine blockForm_mem_GFW (by linarith [S.three_le]) S.p (fun _ => S.Lmat)
    (Matrix.of fun _ _ => s) (fun _ _ => rfl) fun a => ?_
  have hr : ∑ b ∈ Finset.univ.erase a, |(Matrix.of fun _ _ => s : Matrix (Fin n) (Fin n) ℝ) a b|
      = ((n : ℝ) - 1) * s := by
    simp only [of_apply, abs_of_nonneg hs]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn : 1 ≤ n := Fin.pos a
    push_cast [hn]; ring
  rw [hr]
  have hδ1 : (S.δ : ℝ) < 1 := by exact_mod_cast S.δ_lt_one
  have hn1 : 0 ≤ ((n : ℝ) - 1) * s := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos a
    nlinarith
  have heq : S.Lmat - diagonal (Pi.single S.p (((n : ℝ) - 1) * s)) =
      (1 - (S.δ : ℝ)) • vecMulVec (fun _ => (1 : ℝ)) (fun _ => 1) +
        diagonal fun i => (S.δ : ℝ) - (Pi.single S.p (((n : ℝ) - 1) * s) : Fin S.m → ℝ) i := by
    ext i j
    simp only [Seed.Lmat, Matrix.sub_apply, of_apply, diagonal_apply, Matrix.add_apply,
      Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_one]
    split_ifs with h
    · subst h; ring
    · ring
  rw [heq]
  refine PosSemidef.add (PosSemidef.smul ?_ (by linarith)) (PosSemidef.diagonal fun i => ?_)
  · simpa using posSemidef_vecMulVec_self_star (fun _ : Fin S.m => (1 : ℝ))
  · have := S.δ_pos
    have : (0 : ℝ) < S.δ := by exact_mod_cast this
    simp only [Pi.single_apply, Pi.zero_apply]
    split_ifs <;> linarith

/-- Lemma 3.2(a) of the written proof for `Ê` (with the margin `c_E` at `p`). -/
theorem encE_mem {Xb : Matrix (Fin n) (Fin n) ℝ} (hX : Xb.PosSemidef) (hX1 : ∀ a, Xb a a ≤ 1)
    {s cE : ℝ} (hs : 0 ≤ s)
    (hc : ∀ x : Fin S.m → ℝ, cE * x S.p ^ 2 ≤ x ⬝ᵥ S.E.map ((↑) : ℚ → ℝ) *ᵥ x)
    (hsE : ((n : ℝ) - 1) * s ≤ cE) :
    encE S n Xb s ∈ GFW (Idx n S.m) S.m := by
  refine blockForm_mem_GFW (by linarith [S.three_le]) S.p (fun _ => S.E.map ((↑) : ℚ → ℝ))
    (Matrix.of fun a b => s * Xb a b) (fun a b => by simp [psd_symm hX a b]) fun a => ?_
  refine posSemidef_sub_single _ (fun i j => by simp [S.E_symm]) S.p hc ?_
  refine le_trans ?_ hsE
  have := sum_erase_abs_le hX hX1 s a
  simpa [abs_of_nonneg hs] using this

/-- The diagonal block `Q' + γ X̄_aa e_p e_pᵀ` of `V_main`, with `γ = 2 s²`. -/
noncomputable def vBlock (Xb : Matrix (Fin n) (Fin n) ℝ) (α' s : ℝ) (a : Fin n) :
    Matrix (Fin S.m) (Fin S.m) ℝ :=
  seedV S.E S.δ + α' • (1 : Matrix (Fin S.m) (Fin S.m) ℝ) +
    Matrix.of fun i j => if i = S.p ∧ j = S.p then 2 * s ^ 2 * Xb a a else 0

/-- `V̂` in the block form of `blockForm_mem_GFW`. -/
theorem encV_eq (Xb : Matrix (Fin n) (Fin n) ℝ) (α' s : ℝ) :
    encV S Xb α' s = Matrix.fromBlocks (Matrix.of fun x y : Fin n × Fin S.m =>
      if x.1 = y.1 then vBlock S Xb α' s x.1 x.2 y.2
      else if x.2 = S.p ∧ y.2 = S.p then
        (Matrix.of fun a b => 2 * s ^ 2 * Xb a b : Matrix (Fin n) (Fin n) ℝ) x.1 y.1 else 0)
      0 0 1 := by
  simp only [encV, vMain]
  congr 1
  ext x y
  simp only [of_apply, Matrix.add_apply, vBlock]
  by_cases h : x.1 = y.1
  · simp only [h, ite_true]
  · simp only [h, ite_false, zero_add]

/-- Lemma 3.2(a) of the written proof for `V̂`. -/
theorem encV_mem {Xb : Matrix (Fin n) (Fin n) ℝ} (hX : Xb.PosSemidef) (hX1 : ∀ a, Xb a a ≤ 1)
    {s cE α' : ℝ} (hα' : 0 ≤ α')
    (hc : ∀ x : Fin S.m → ℝ, cE * x S.p ^ 2 ≤ x ⬝ᵥ S.E.map ((↑) : ℚ → ℝ) *ᵥ x)
    (hsV : ((n : ℝ) - 1) * (2 * s ^ 2) ≤ cE) :
    encV S Xb α' s ∈ GFW (Idx n S.m) S.m := by
  rw [encV_eq]
  refine blockForm_mem_GFW (by linarith [S.three_le]) S.p _ _
    (fun a b => by simp [psd_symm hX a b]) fun a => ?_
  set r := ∑ b ∈ Finset.univ.erase a,
    |(Matrix.of fun a b => 2 * s ^ 2 * Xb a b : Matrix (Fin n) (Fin n) ℝ) a b| with hr
  have hr1 : r ≤ cE := by
    refine le_trans ?_ hsV
    have := sum_erase_abs_le hX hX1 (2 * s ^ 2) a
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * s ^ 2)] at this
    rw [hr]; simpa only [of_apply] using this
  have hXa : 0 ≤ Xb a a := hX.diag_nonneg
  have heq : vBlock S Xb α' s a - diagonal (Pi.single S.p r) =
      (seedV S.E S.δ - S.E.map ((↑) : ℚ → ℝ)) +
        (S.E.map ((↑) : ℚ → ℝ) - diagonal (Pi.single S.p cE)) +
        diagonal fun i => α' + (Pi.single S.p (cE + 2 * s ^ 2 * Xb a a - r) : Fin S.m → ℝ) i := by
    ext i j
    simp only [vBlock, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply,
      of_apply, diagonal_apply, smul_eq_mul, Pi.single_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hip : i = S.p
      · subst hip; simp; ring
      · simp [hip]
    · have : ¬ (i = S.p ∧ j = S.p) := fun h => hij (h.1.trans h.2.symm)
      simp [hij, this]
  rw [heq]
  refine PosSemidef.add (PosSemidef.add (seedV_sub_E_posSemidef S)
    (posSemidef_sub_single _ (fun i j => by simp [S.E_symm]) S.p hc le_rfl))
    (PosSemidef.diagonal fun i => ?_)
  simp only [Pi.single_apply, Pi.zero_apply]
  split_ifs <;> nlinarith [sq_nonneg s]

/-- Lemma 3.1(a) of the written proof: `(Â, L̂, L̂)` is a real PPT triple. -/
theorem encOuter_ppt {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hsL : ((n : ℝ) - 1) * s ≤ S.δ) :
    PPTPair (encA S n t s) (encL S n s) := by
  have hδ0 : (0 : ℝ) < S.δ := by exact_mod_cast S.δ_pos
  have hδ1 : (S.δ : ℝ) < 1 := by exact_mod_cast S.δ_lt_one
  refine ⟨fun x y => ?_, fun x => ?_, fun x y => ?_, GFW.posSemidef (encL_mem S hs hsL),
    fun x y hxy => ?_⟩
  · rcases x with ⟨a, i⟩ | ⟨a, i⟩ <;> rcases y with ⟨b, j⟩ | ⟨b, j⟩ <;>
      simp only [encL, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, of_apply, Matrix.zero_apply, one_apply, Seed.Lmat]
    · by_cases hab : a = b
      · subst hab; simp [eq_comm]
      · simp [hab, Ne.symm hab, and_comm]
    · simp [eq_comm]
  · rcases x with ⟨a, i⟩ | ⟨a, i⟩ <;> simp [encL, encA, Seed.Lmat, a_self]
  · rcases x with ⟨a, i⟩ | ⟨a, i⟩ <;> rcases y with ⟨b, j⟩ | ⟨b, j⟩ <;>
      simp only [encA, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, of_apply, Matrix.zero_apply, one_apply]
    · split_ifs
      · exact (zpow_pos ht _).le
      · exact hs
      · exact le_rfl
    all_goals first | exact le_rfl | (split_ifs <;> norm_num)
  · rcases x with ⟨a, i⟩ | ⟨a, i⟩ <;> rcases y with ⟨b, j⟩ | ⟨b, j⟩ <;>
      simp only [encA, encL, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, of_apply, Matrix.zero_apply, one_apply]
    · by_cases hab : a = b
      · subst hab
        have hij : i ≠ j := fun h => hxy (by rw [h])
        simp only [ite_true, Seed.Lmat, of_apply, if_neg hij, S.a_anti i j]
        rw [← zpow_add₀ ht.ne', add_neg_cancel, zpow_zero]
        nlinarith
      · simp only [if_neg hab, if_neg (Ne.symm hab)]
        split_ifs <;> first | nlinarith | (exfalso; tauto)
    · simp
    · simp
    · have : (a, i) ≠ (b, j) := fun h => hxy (by rw [h])
      simp [this]

/-- Lemma 3.1(a) of the written proof: `(D̂, Ê, Ê)` is a real PPT triple. -/
theorem encInner_ppt {Xb : Matrix (Fin n) (Fin n) ℝ} (hX : Xb.PosSemidef) (hX1 : ∀ a, Xb a a ≤ 1)
    {t α' s cE : ℝ} (κ : ℕ) (ht : 0 < t) (hs : 0 ≤ s) (hα' : 0 ≤ α')
    (hc : ∀ x : Fin S.m → ℝ, cE * x S.p ^ 2 ≤ x ⬝ᵥ S.E.map ((↑) : ℚ → ℝ) *ᵥ x)
    (hsE : ((n : ℝ) - 1) * s ≤ cE) (hsR : ((n : ℝ) - 1) * s ^ 2 ≤ α') :
    PPTPair (encD S n Xb t α' s κ) (encE S n Xb s) := by
  refine ⟨fun x y => ?_, fun x => ?_, fun x y => ?_, GFW.posSemidef (encE_mem S hX hX1 hs hc hsE),
    fun x y hxy => ?_⟩
  · rcases x with ⟨a, i⟩ | ⟨a, i⟩ <;> rcases y with ⟨b, j⟩ | ⟨b, j⟩ <;>
      simp only [encE, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, of_apply, Matrix.zero_apply, one_apply]
    · by_cases hab : a = b
      · subst hab; simp [S.E_symm]
      · simp [hab, Ne.symm hab, and_comm, psd_symm hX a b]
    · simp [eq_comm]
  · rcases x with ⟨a, i⟩ | ⟨a, i⟩
    · simp [encE, encD, Seed.D, abs_of_pos (E_diag_pos S i)]
    · simp [encE, encD]
  · rcases x with ⟨a, i⟩ | ⟨a, i⟩ <;> rcases y with ⟨b, j⟩ | ⟨b, j⟩ <;>
      simp only [encD, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, of_apply, Matrix.zero_apply, one_apply]
    · split_ifs
      · exact D_nonneg S _ _
      · exact hs
      · exact le_rfl
    · exact le_rfl
    · simp only [encR, of_apply]
      have hXa : 0 ≤ Xb a a := hX.diag_nonneg
      split_ifs
      · nlinarith [sq_nonneg s]
      · linarith
      · exact mul_nonneg (Nat.cast_nonneg _) (P_nonneg S ht _ _)
      · exact le_rfl
    · split_ifs <;> norm_num
  · rcases x with ⟨a, i⟩ | ⟨a, i⟩ <;> rcases y with ⟨b, j⟩ | ⟨b, j⟩ <;>
      simp only [encD, encE, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, of_apply, Matrix.zero_apply, one_apply]
    · by_cases hab : a = b
      · subst hab
        simp only [ite_true, Seed.D, of_apply, S.E_symm j i]
        rw [sq, abs_mul_abs_self]
      · simp only [if_neg hab, if_neg (Ne.symm hab)]
        have := abs_le_one_of_psd hX hX1 a b
        have h2 : Xb a b ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (Xb a b)]
        split_ifs <;> first | nlinarith [sq_nonneg s] | (exfalso; tauto)
    · simp
    · simp
    · have : (a, i) ≠ (b, j) := fun h => hxy (by rw [h])
      simp [this]

end FactorWidthTwoPptChannelCompositions.Encode
