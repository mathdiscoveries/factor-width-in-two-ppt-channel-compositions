/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Gap.Defs
public import FactorWidthTwoPptChannelCompositions.Cones
public import FactorWidthTwoPptChannelCompositions.Gap.Yes
public import FactorWidthTwoPptChannelCompositions.Gap.No

/-! # The two directions of the gap

Section 4 of the written proof (Lemmas 4.1–4.3), for literal lists of length `3 M`: a satisfiable
list gives `Y_φ ∈ FW_k` with `k = 12 M + 1`; a list with `M ≥ 1` in which every assignment makes
at most `15/16` of the clauses true gives a matrix whose entrywise distance from `FW_K`,
`K = k + ⌊k/256⌋`, is at least `1 / (81 N² + 1)`, `N = 25 M + 1`. Also the passage from formulas to
literal lists and the copies of Theorem B. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions

open Matrix

theorem length_litList (φ : E3CNF) : (litList φ).length = 3 * φ.clauses.length :=
  Gap.length_litList' φ

theorem litSatisfiable_of_satisfiable (φ : E3CNF) (h : φ.Satisfiable) :
    LitSatisfiable (litList φ) :=
  Gap.litSatisfiable_of_satisfiable' φ h

theorem litNo_of_no (φ : E3CNF) (h1 : φ.clauses ≠ [])
    (h2 : ∀ σ, (φ.numSat σ : ℝ) ≤ (7 / 8 + 1 / 16) * φ.clauses.length) :
    LitNo (litList φ) :=
  Gap.litNo_of_no' φ h1 h2

theorem length_litCopies (L : List (ℕ × Bool)) (V r : ℕ) :
    (litCopies L V r).length = r * L.length :=
  Gap.length_litCopies' L V r

/-- The copies `φ^(r)` of Theorem B, satisfiable case. -/
theorem litSatisfiable_copies (L : List (ℕ × Bool)) (V r : ℕ) (h3 : L.length % 3 = 0)
    (hV : ∀ l ∈ L, l.1 < V) (h : LitSatisfiable L) : LitSatisfiable (litCopies L V r) :=
  Gap.litSatisfiable_copies' L V r h3 hV h

/-- The copies `φ^(r)` of Theorem B, unsatisfiable case. -/
theorem litNo_copies (L : List (ℕ × Bool)) (V r : ℕ) (h3 : L.length % 3 = 0)
    (hV : ∀ l ∈ L, l.1 < V) (hr : 1 ≤ r) (h : LitNo L) : LitNo (litCopies L V r) :=
  Gap.litNo_copies' L V r h3 hr h

theorem yEntry_zero_zero (L : List (ℕ × Bool)) : yEntry L 0 0 = 1 :=
  Gap.yEntry_zero_zero' L

theorem yEntry_diag (L : List (ℕ × Bool)) (x : ℕ) :
    0 ≤ yEntry L x x ∧ yEntry L x x ≤ 144 * (L.length / 3) + 1 :=
  Gap.yEntry_diag' L x

theorem yMat_posSemidef (L : List (ℕ × Bool)) : ((yMat L).map ((↑) : ℚ → ℝ)).PosSemidef :=
  Gap.yMat_posSemidef' L

/-- Lemmas 4.1(c) and 4.2 of the written proof. -/
theorem yMat_yes (L : List (ℕ × Bool)) (h3 : L.length % 3 = 0) (h : LitSatisfiable L) :
    (yMat L).map ((↑) : ℚ → ℝ) ∈ FW (25 * (L.length / 3) + 1) (12 * (L.length / 3) + 1) :=
  Gap.yMat_yes' L h

/-- Lemmas 4.1(b) and 4.3 of the written proof. -/
theorem yMat_no (L : List (ℕ × Bool)) (h3 : L.length % 3 = 0) (h : LitNo L) :
    ∀ Z ∈ FW (25 * (L.length / 3) + 1)
        (12 * (L.length / 3) + 1 + (12 * (L.length / 3) + 1) / 256),
      ∃ x y, 1 ≤ (81 * ((25 * (L.length / 3) + 1 : ℕ) : ℝ) ^ 2 + 1) *
        |Z x y - ((yMat L x y : ℚ) : ℝ)| :=
  Gap.yMat_no' L h

end FactorWidthTwoPptChannelCompositions
