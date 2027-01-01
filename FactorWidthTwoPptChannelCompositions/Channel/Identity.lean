/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Cones
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

/-! # The output for a list without clauses, and the gap in `ℝ≥0∞`

The map of Theorem C in the written proof starts from a formula with at least one clause. For the
empty literal list the map outputs two copies of the identity channel on `1 × 1` matrices with the
bound `k = m`; this input satisfies the promise and its composite triple has TCP width at most
`m`. Also: a triple that is not in `TCP^K` with `K = k + ⌊k/256⌋` has TCP width greater than
`(1 + 1/256) k`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Channel
open FactorWidthTwoPptChannelCompositions Matrix Function
open scoped ENNReal ComplexOrder

/-- The triple `(1, 1, 1)` of order `1`: its DOC map is the identity on `1 × 1` matrices. -/
def idTriple : DOCTriple 1 := DOCTriple.mk 1 1 1

/-- The input of the TCP-width problem made of two copies of `idTriple` and the bound `k`. -/
abbrev idPair (k : ℕ) : DOCPairInstance := DOCPairInstance.mk 1 1 1 1 1 1 1 k

/-- Needed for the output on lists without clauses. -/
private theorem fin1_eq (i : Fin 1) : i = 0 := Subsingleton.elim _ _

/-- Needed for the output on lists without clauses. -/
private theorem docMap_id (Y : Matrix (Fin 1) (Fin 1) ℂ) : docMap idTriple Y = Y := by
  ext i j
  rw [fin1_eq i, fin1_eq j]
  simp [docMap, idTriple]

/-- Needed for the output on lists without clauses. -/
private theorem choi_id : choi (fun Y : Matrix (Fin 1) (Fin 1) ℂ => Y) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [fin1_eq i, fin1_eq j, fin1_eq k, fin1_eq l]
  simp [choi]

/-- Needed for the output on lists without clauses. -/
private theorem choi_docMap_id : choi (docMap idTriple) = 1 := by
  rw [show docMap idTriple = fun Y => Y from funext docMap_id, choi_id]

/-- Needed for the output on lists without clauses. -/
private theorem pt_one : partialTranspose (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [fin1_eq i, fin1_eq j, fin1_eq k, fin1_eq l]
  simp [partialTranspose]

/-- Needed for the output on lists without clauses. -/
private theorem one_mem_FW : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ FW 1 1 := by
  refine ⟨1, fun _ _ => 1, fun s => ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · ext i j
    rw [fin1_eq i, fin1_eq j]
    simp [vecMulVec]

/-- Needed for the output on lists without clauses. -/
private theorem fw_one_le : fw (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ 1 := by
  unfold fw; exact iInf_le_of_le 1 (iInf_le_of_le one_mem_FW (by simp))

/-- Needed for the output on lists without clauses. -/
private theorem idTriple_comp : idTriple.comp idTriple = idTriple := by
  have hA : idTriple.A * idTriple.A = 1 := by simp [idTriple]
  simp only [DOCTriple.comp, hA]
  unfold idTriple
  congr 1 <;> ext i j <;> rw [fin1_eq i, fin1_eq j] <;> simp

/-- Needed for the output on lists without clauses. -/
private theorem idTriple_inTCP : InTCP 1 idTriple := by
  refine ⟨1, fun _ _ => 1, fun _ _ => 1, fun s => ?_, fun i j => ?_, fun i j => ?_,
    fun i j => ?_⟩
  · exact (Finset.card_filter_le _ _).trans (by simp)
  all_goals rw [fin1_eq i, fin1_eq j]; simp [idTriple]

/-- Needed for the output on lists without clauses. -/
private theorem idTriple_isRealDOC : idTriple.IsRealDOC :=
  ⟨isSymm_one, isSymm_one, fun _ => ⟨rfl, rfl⟩⟩

/-- Needed for the output on lists without clauses. -/
private theorem idTriple_channel : IsChannel (docMap idTriple) :=
  ⟨choi_docMap_id ▸ PosSemidef.one, fun Y => by rw [docMap_id]⟩

/-- Needed for the output on lists without clauses. -/
private theorem idTriple_strictPPT : IsStrictPPT (docMap idTriple) := by
  refine ⟨?_, ?_⟩
  · rw [choi_docMap_id]; exact PosDef.one
  · rw [choi_docMap_id, pt_one]; exact PosDef.one

/-- Needed for the output on lists without clauses. -/
private theorem idTriple_eb : IsEntanglementBreaking (docMap idTriple ∘ docMap idTriple) := by
  refine ⟨1, fun _ _ => 1, fun _ _ => 1, ?_⟩
  have : docMap idTriple ∘ docMap idTriple = fun Y => Y := by
    funext Y; simp [docMap_id]
  rw [this, choi_id]
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [fin1_eq i, fin1_eq j, fin1_eq k, fin1_eq l]
  simp [vecMulVec]

/-- Needed for the output on lists without clauses. -/
private theorem idPair_first (k : ℕ) : (idPair k).first = idTriple := by
  simp only [idPair, DOCPairInstance.first, idTriple]
  congr 1 <;> ext i j <;> rw [fin1_eq i, fin1_eq j] <;> simp

/-- Needed for the output on lists without clauses. -/
private theorem idPair_second (k : ℕ) : (idPair k).second = idTriple := by
  simp only [idPair, DOCPairInstance.second, idTriple]
  congr 1 <;> ext i j <;> rw [fin1_eq i, fin1_eq j] <;> simp

/-- Needed for the output on lists without clauses. -/
private theorem idPair_promise (m k : ℕ) (hm : 1 ≤ m) (hk : m ≤ k) :
    DOCPairInstance.Promise m (idPair k) := by
  have hfw : fw (idTriple.comp idTriple).B ≤ m ∧ fw (idTriple.comp idTriple).C ≤ m := by
    rw [idTriple_comp]
    exact ⟨fw_one_le.trans (by exact_mod_cast hm), fw_one_le.trans (by exact_mod_cast hm)⟩
  unfold DOCPairInstance.Promise
  rw [idPair_first, idPair_second]
  exact ⟨idTriple_isRealDOC, idTriple_isRealDOC, idTriple_channel, idTriple_channel,
    idTriple_strictPPT, idTriple_strictPPT, idTriple_eb, hfw.1, hfw.2, hk⟩

/-- The output for a list without clauses satisfies the promise and the YES bound. -/
theorem idPair_props (m : ℕ) (hm : 1 ≤ m) :
    DOCPairInstance.Promise m (idPair m) ∧
      tcpWidth ((idPair m).first.comp (idPair m).second) ≤ (idPair m).k := by
  refine ⟨idPair_promise m m hm le_rfl, ?_⟩
  rw [idPair_first, idPair_second, idTriple_comp, tcpWidth_le_iff]
  exact GInTCP_mono hm idTriple_inTCP

/-- The NO bound of Theorem C: a triple outside `TCP^K`, `K = k + ⌊k/256⌋`, has TCP width greater
than `(1 + 1/256) k`. -/
theorem gap_of_not_inTCP {d k : ℕ} (T : DOCTriple d) (h : ¬ InTCP (k + k / 256) T) :
    (1 + 1 / 256 : ℝ≥0∞) * k < tcpWidth T := by
  by_contra hle
  rw [not_lt] at hle
  induction hw : tcpWidth T using ENat.recTopCoe with
  | top =>
    rw [hw, ENat.toENNReal_top] at hle
    exact (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top k)) (top_le_iff.1 hle)
  | coe w =>
    rw [hw, ENat.toENNReal_coe] at hle
    have h1 : (256 * w : ℝ≥0∞) ≤ 257 * k := by
      calc (256 * w : ℝ≥0∞) ≤ 256 * ((1 + 1 / 256) * k) := by gcongr
        _ = 257 * k := by
          rw [← mul_assoc, mul_add, mul_one, one_div,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
          norm_num
    have h2 : 256 * w ≤ 257 * k := by exact_mod_cast h1
    refine h ((tcpWidth_le_iff T _).1 ?_)
    rw [hw]
    exact_mod_cast (show w ≤ k + k / 256 by omega)

end FactorWidthTwoPptChannelCompositions.Channel
