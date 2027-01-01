/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Reduction.Lits
public import FactorWidthTwoPptChannelCompositions.Lits.Instance
public import FactorWidthTwoPptChannelCompositions.Lits.Gap

/-! # Theorem B

Section 4.3 of the written proof: given Håstad's theorem, distinguishing `fw(X) ≤ k` from
`fw(X) > (1 + 1/256) k` for rational positive semidefinite `X` is NP-hard under polynomial-time
many-one reductions, also under the promise `k ≥ k_min` for any fixed `k_min`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions

open scoped ENNReal

/-- Theorem B of the written proof, with the promise `kmin ≤ k`. -/
theorem fw_gap_np_hard_ge_proof (hH : HastadE3SAT) (kmin : ℕ) :
    PromiseNPHard encFW (fun I => fw (I.X.map ((↑) : ℚ → ℝ)) ≤ I.k)
      (fun I => (1 + 1 / 256 : ℝ≥0∞) * I.k < fw (I.X.map ((↑) : ℚ → ℝ)))
      (fun I => (I.X.map ((↑) : ℚ → ℝ)).PosSemidef ∧ kmin ≤ I.k) := by
  refine promiseNPHard_of_lits hH encFW _ _ _ (Lits.fwInst kmin) (Lits.polyTime_encFW_fwInst kmin)
    (fun L h3 hL => ?_) (fun L h3 hL => ?_)
  · by_cases hM : L.length / 3 = 0
    · rw [Lits.fwInst_of_eq_zero kmin hM]
      refine ⟨⟨?_, le_rfl⟩, ?_⟩
      · rw [Matrix.map_zero _ (by simp)]
        exact Matrix.PosSemidef.zero
      · rw [Matrix.map_zero _ (by simp), fw_le_iff]
        exact GFW_zero_mem _
    · rw [Lits.fwInst_of_ne_zero kmin hM]
      obtain ⟨hC3, hCM⟩ := Lits.copiesOf_length kmin L h3
      refine ⟨⟨yMat_posSemidef _, ?_⟩, (fw_le_iff _ _).2 (yMat_yes _ hC3
        (litSatisfiable_copies L _ _ h3 (Lits.lt_varBound L) hL))⟩
      show kmin ≤ 12 * ((Lits.copiesOf kmin L).length / 3) + 1
      rw [hCM]
      have : kmin + 1 ≤ (kmin + 1) * (L.length / 3) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  · have hM : L.length / 3 ≠ 0 := by have := hL.1; omega
    rw [Lits.fwInst_of_ne_zero kmin hM]
    obtain ⟨hC3, hCM⟩ := Lits.copiesOf_length kmin L h3
    have hNo : LitNo (Lits.copiesOf kmin L) :=
      litNo_copies L _ (kmin + 1) h3 (Lits.lt_varBound L) (by omega) hL
    refine ⟨⟨yMat_posSemidef _, ?_⟩, ?_⟩
    · show kmin ≤ 12 * ((Lits.copiesOf kmin L).length / 3) + 1
      rw [hCM]
      have : kmin + 1 ≤ (kmin + 1) * (L.length / 3) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · exact Lits.gap_of_no _ hC3 hNo

end FactorWidthTwoPptChannelCompositions
