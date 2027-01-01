/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Encode.Basic
public import FactorWidthTwoPptChannelCompositions.Encoding.Defs

/-! # Block matrices of the encoding in `FW_m`

The splitting in the proof of Lemma 3.2(a) of the written proof, for any matrix on `Idx n m` of
the shape of `L̂`, `Ê` and `V̂`: blocks `K^a` on the diagonal, the entries `Y_ab` between the `p`
coordinates of distinct blocks, and the identity on the auxiliary coordinates. If `m ≥ 2`, `Y` is
symmetric and every `K^a - (∑_{b ≠ a} |Y_ab|) e_p e_pᵀ` is positive semidefinite, the matrix is in
`FW_m`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Encode

open Matrix

variable {n m : ℕ}

/-- The matrix with a single `1` in each row `i`, at the main coordinate `(a, i)`. -/
def blockProj (n m : ℕ) (a : Fin n) : Matrix (Fin m) (Idx n m) ℝ :=
  Matrix.of fun i y => if y = Sum.inl (a, i) then 1 else 0

/-- Entries of the block embedding, used for the blocks of Lemma 3.2(a). -/
theorem blockEmb_apply (a : Fin n) (K : Matrix (Fin m) (Fin m) ℝ) (x y : Idx n m) :
    ((blockProj n m a)ᴴ * K * blockProj n m a) x y =
      Sum.elim (fun u => Sum.elim (fun v => if u.1 = a ∧ v.1 = a then K u.2 v.2 else 0)
        (fun _ => 0) y) (fun _ => 0) x := by
  simp only [mul_apply, conjTranspose_apply, blockProj, of_apply, star_trivial]
  rcases x with ⟨b, i⟩ | u <;> rcases y with ⟨c, j⟩ | v <;>
    simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, eq_comm]
  by_cases h1 : a = b <;> by_cases h2 : a = c <;> simp [h1, h2, eq_comm]

/-- The splitting in the proof of Lemma 3.2(a) of the written proof. -/
theorem blockForm_mem_GFW (hm : 2 ≤ m) (p : Fin m) (K : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY : ∀ a b, Y b a = Y a b)
    (hK : ∀ a, (K a - diagonal (Pi.single p (∑ b ∈ Finset.univ.erase a, |Y a b|))).PosSemidef) :
    Matrix.fromBlocks (Matrix.of fun x y : Fin n × Fin m => if x.1 = y.1 then K x.1 x.2 y.2
      else if x.2 = p ∧ y.2 = p then Y x.1 y.1 else 0) 0 0 1 ∈ GFW (Idx n m) m := by
  set r : Fin n → ℝ := fun a => ∑ b ∈ Finset.univ.erase a, |Y a b| with hr
  have hr0 : ∀ a, 0 ≤ r a := fun a => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set K' : Fin n → Matrix (Fin m) (Fin m) ℝ := fun a => K a - diagonal (Pi.single p (r a))
  set Z0 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ := Matrix.of fun x y =>
    if x.2 = p ∧ y.2 = p then (if x.1 = y.1 then r x.1 else Y x.1 y.1) else 0 with hZ0
  set Z : Matrix (Idx n m) (Idx n m) ℝ := Matrix.fromBlocks Z0 0 0 0 with hZ
  set Dg : Matrix (Idx n m) (Idx n m) ℝ := diagonal (Sum.elim (fun _ => 0) (fun _ => 1)) with hDg
  have hdecomp : Matrix.fromBlocks (Matrix.of fun x y : Fin n × Fin m => if x.1 = y.1 then
      K x.1 x.2 y.2 else if x.2 = p ∧ y.2 = p then Y x.1 y.1 else 0) 0 0 1 =
      (∑ a, (blockProj n m a)ᴴ * K' a * blockProj n m a) + Z + Dg := by
    ext x y
    simp only [Matrix.add_apply, Matrix.sum_apply, blockEmb_apply]
    rcases x with ⟨a, i⟩ | u <;> rcases y with ⟨b, j⟩ | v
    · simp only [fromBlocks_apply₁₁, of_apply, Sum.elim_inl, hZ, hZ0, hDg, diagonal_apply,
        Sum.inl.injEq, Prod.mk.injEq, K', Matrix.sub_apply]
      by_cases hab : a = b
      · subst hab
        simp only [and_self, ite_true]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, true_and]
        by_cases hij : i = j
        · subst hij; by_cases hip : i = p
          · subst hip; simp
          · simp [hip]
        · have : ¬ (i = p ∧ j = p) := fun h => hij (h.1.trans h.2.symm)
          simp [hij, this]
      · have : ∀ c, ¬ (a = c ∧ b = c) := fun c h => hab (h.1.trans h.2.symm)
        simp [hab, this]
    · simp [hZ, hDg]
    · simp [hZ, hDg]
    · simp only [hZ, hDg, fromBlocks_apply₂₂, Sum.elim_inr, diagonal_apply, Sum.inr.injEq,
        Matrix.one_apply]
      simp
  rw [hdecomp]
  refine GFW_add_mem (GFW_add_mem (GFW_sum_mem _ _ fun a _ => ?_) (GFW_mono hm ?_))
    (GFW_mono (by omega) (GFW_diagonal _ ?_))
  · have hpsd : ((blockProj n m a)ᴴ * K' a * blockProj n m a).PosSemidef :=
      (hK a).conjTranspose_mul_mul_same _
    refine GFW_mono ?_ (GFW_of_posSemidef_support hpsd
      (Finset.univ.image fun i => (Sum.inl (a, i) : Idx n m)) ?_)
    · exact Finset.card_image_le.trans (by simp)
    · intro x y hxy
      rw [blockEmb_apply] at hxy
      rcases x with ⟨b, i⟩ | u
      · rcases y with ⟨c, j⟩ | v
        · simp only [Sum.elim_inl] at hxy
          split_ifs at hxy with h
          · simp [h.1]
          · exact absurd rfl hxy
        · simp at hxy
      · simp at hxy
  · refine sdd_mem_GFW Z (fun x y => ?_) (fun x => ?_)
    · rcases x with ⟨a, i⟩ | u <;> rcases y with ⟨b, j⟩ | v <;> simp only [hZ, hZ0,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        of_apply, Matrix.zero_apply]
      by_cases hab : a = b
      · subst hab; simp [and_comm]
      · simp [hab, Ne.symm hab, hY a b, and_comm]
    · rcases x with ⟨a, i⟩ | u
      · rw [Fintype.sum_sum_type]
        simp only [hZ, hZ0, fromBlocks_apply₁₁, fromBlocks_apply₁₂, of_apply,
          Matrix.zero_apply, abs_zero, Finset.sum_const_zero, add_zero]
        by_cases hip : i = p
        · subst hip
          simp only [true_and, and_true, ite_true]
          rw [Fintype.sum_prod_type]
          simp only [apply_ite (fun x : ℝ => |x|), abs_zero]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          simp only [ite_true, abs_of_nonneg (hr0 a)]
          have : ∑ x ∈ Finset.univ.erase a, (if a = x then r a else |Y a x|) = r a :=
            Finset.sum_congr rfl fun b hb => by
              rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hb))]
          rw [this]; linarith
        · simp [hip]
      · simp [hZ]
  · intro x; rcases x with _ | _ <;> simp
