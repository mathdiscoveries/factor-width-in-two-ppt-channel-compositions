/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Lits.Instance
public import Mathlib.Order.SuccPred.ENat

/-! # The two sides of the gap for the instance of Theorem B

The number of clauses of the copies `copiesOf kmin L`, and the NO side of Theorem B: for a list
of the second kind (`LitNo`) with `M` clauses, the factor width of `Y_φ` exceeds
`(1 + 1/256) (12 M + 1)`. -/
@[expose] public section
noncomputable section
namespace FactorWidthTwoPptChannelCompositions.Lits

open scoped ENNReal

/-- Needed in the proof of Theorem B, case `M = 0`. -/
theorem fwInst_of_eq_zero (kmin : ℕ) {L : List (ℕ × Bool)} (h : L.length / 3 = 0) :
    fwInst kmin L = ⟨1, 0, kmin⟩ := by
  unfold fwInst; split_ifs; rfl

/-- Needed in the proof of Theorem B, case `M ≥ 1`. -/
theorem fwInst_of_ne_zero (kmin : ℕ) {L : List (ℕ × Bool)} (h : L.length / 3 ≠ 0) :
    fwInst kmin L = ⟨25 * ((copiesOf kmin L).length / 3) + 1, yMat (copiesOf kmin L),
      12 * ((copiesOf kmin L).length / 3) + 1⟩ := by
  unfold fwInst; split_ifs; · exact absurd ‹_› h
  rfl

/-- The promise part of the proof of Theorem B (the copies `φ^(r)`, `r = kmin + 1`). -/
theorem copiesOf_length (kmin : ℕ) (L : List (ℕ × Bool)) (h3 : L.length % 3 = 0) :
    (copiesOf kmin L).length % 3 = 0 ∧
      (copiesOf kmin L).length / 3 = (kmin + 1) * (L.length / 3) := by
  obtain ⟨M, hM⟩ : ∃ M, L.length = 3 * M := ⟨L.length / 3, by omega⟩
  rw [copiesOf, length_litCopies, hM, show (kmin + 1) * (3 * M) = 3 * ((kmin + 1) * M) by ring,
    Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
  omega

/-- The last inequality of Lemma 4.3(c) of the written proof. -/
theorem gap_arith (k : ℕ) :
    (1 + 1 / 256 : ℝ≥0∞) * (k : ℝ≥0∞) < ((k + k / 256 + 1 : ℕ) : ℝ≥0∞) := by
  have h : 257 * k < 256 * (k + k / 256 + 1) := by omega
  have h' : (257 * k : ℝ) < 256 * ((k + k / 256 + 1 : ℕ) : ℝ) := by exact_mod_cast h
  have e : (1 + 1 / 256 : ℝ≥0∞) = ENNReal.ofReal (1 + 1 / 256) := by
    rw [ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  rw [e, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  linarith

/-- Lemma 4.3(c) of the written proof, the part on `fw(Y_φ)`, from `yMat_no` with
`Z = Y_φ`. -/
theorem gap_of_no (L : List (ℕ × Bool)) (h3 : L.length % 3 = 0) (h : LitNo L) :
    (1 + 1 / 256 : ℝ≥0∞) * ((12 * (L.length / 3) + 1 : ℕ) : ℝ≥0∞) <
      fw ((yMat L).map ((↑) : ℚ → ℝ)) := by
  set k := 12 * (L.length / 3) + 1
  have hnot : (yMat L).map ((↑) : ℚ → ℝ) ∉ FW (25 * (L.length / 3) + 1) (k + k / 256) := by
    intro hY
    obtain ⟨x, y, hxy⟩ := yMat_no L h3 h _ hY
    simp at hxy
    exact absurd hxy (by norm_num)
  have hlt : ((k + k / 256 : ℕ) : ℕ∞) < fw ((yMat L).map ((↑) : ℚ → ℝ)) := by
    rw [lt_iff_not_ge, fw_le_iff]
    exact hnot
  have hle : ((k + k / 256 + 1 : ℕ) : ℕ∞) ≤ fw ((yMat L).map ((↑) : ℚ → ℝ)) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact ENat.natCast_add_one_le_iff.2 hlt
  exact (gap_arith k).trans_le (ENat.natCast_le_toENNReal.2 hle)

end FactorWidthTwoPptChannelCompositions.Lits
end
end
