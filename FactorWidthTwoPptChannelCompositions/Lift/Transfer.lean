/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Seed.Data
public import Mathlib.Data.Fintype.EquivFin

/-! # From a finite index type to `Fin m`

The data of a `PreSeed` indexed by any finite type `Ω` with at least three elements, transported
to `Fin m` with `m = |Ω|` through `Fintype.equivFin` (Section 2.4 of the written proof: `m = |Ω|`).
The positivity of `zᵀ H z` is asked for real vectors `z` and integers `q` with
`t u v ≤ q u - q v` for all distinct `u, v` with `z u ≠ 0 ≠ z v`, and the trace condition as
`∑ u, ∑ v, H u v V v u < 0` with `V` the matrix `V_δ` of `seedV`, indexed by `Ω`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace Lift

open Matrix

/-- The construction of a `PreSeed` from data indexed by a finite type (Section 2.4: `Ω` is
identified with `Fin m`). -/
theorem preSeed_of {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (hm : 3 ≤ Fintype.card Ω)
    (a : Ω → Ω → ℤ) (ha_abs : ∀ u z, |a u z| ≤ 1) (ha_anti : ∀ u z, a z u = -a u z)
    (E : Matrix Ω Ω ℚ) (hE_symm : ∀ u z, E z u = E u z)
    (hE_pos : (E.map ((↑) : ℚ → ℝ)).PosDef) (ha0 : ∀ u z, E u z ≠ 0 → a u z = 0)
    (t : Ω → Ω → ℤ) (ht_le : ∀ u v z, E z v ≠ 0 → t u v ≤ a u z)
    (ht_att : ∀ u v, ∃ z, E z v ≠ 0 ∧ a u z = t u v)
    (δ : ℚ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (H : Matrix Ω Ω ℝ) (hHs : ∀ u v, H v u = H u v)
    (hHn : ∀ (z : Ω → ℝ) (q : Ω → ℤ),
      (∀ u v, z u ≠ 0 → z v ≠ 0 → u ≠ v → t u v ≤ q u - q v) → 0 ≤ z ⬝ᵥ H *ᵥ z)
    (hneg : ∑ u, ∑ v, H u v *
      (if v = u then ∑ z, |(E z u : ℝ)| else 2 * (1 - (δ : ℝ)) * (E v u : ℝ)) < 0) :
    Nonempty PreSeed := by
  set e := Fintype.equivFin Ω
  refine ⟨{
    m := Fintype.card Ω
    three_le := hm
    a := fun i j => a (e.symm i) (e.symm j)
    a_abs := fun i j => ha_abs _ _
    a_anti := fun i j => ha_anti _ _
    E := E.submatrix e.symm e.symm
    E_symm := fun i j => hE_symm _ _
    E_posDef := ?_
    a_eq_zero := fun i j hij => ha0 _ _ hij
    h := fun i j => t (e.symm i) (e.symm j)
    h_le := fun i j k hk => ht_le _ _ _ hk
    h_attained := fun i j => ?_
    δ := δ
    δ_pos := hδ0
    δ_lt_one := hδ1
    H := H.submatrix e.symm e.symm
    H_symm := fun i j => hHs _ _
    H_nonneg := ?_
    H_neg := ?_ }⟩
  · rw [← Matrix.submatrix_map]
    exact hE_pos.submatrix e.symm.injective
  · obtain ⟨z, hz, hz'⟩ := ht_att (e.symm i) (e.symm j)
    exact ⟨e z, by simpa using hz, by simpa using hz'⟩
  · rintro z ⟨q, hq⟩
    have key := hHn (fun x => z (e x)) (fun x => q (e x)) (fun u v hu hv huv => by
      have := hq (e u) hu (e v) hv (e.injective.ne huv)
      simpa using this)
    convert key using 1
    simp only [dotProduct, mulVec, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp e]
    simp
  · convert hneg using 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, seedV, Matrix.of_apply,
      Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
    congr 1
    split_ifs with hyx
    · subst hyx
      rw [← Equiv.sum_comp e]
      simp
    · rfl

end Lift
end FactorWidthTwoPptChannelCompositions
