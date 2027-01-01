/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Gap.Defs
public import FactorWidthTwoPptChannelCompositions.Arith

/-! # The entries of `Y_φ` in polynomial time

The functions `slotVar`, `slotSgn`, `coordKind`, `coordIdx`, `coordSgn`, `clauseVarCoef`,
`pairClauseDot`, `rowDot` and `yEntry` of `Gap/Defs` are computed in polynomial time, stated in
the compositional form used by `fun_prop`. Sums over `Finset.range 3` are written out as three
terms. -/
@[expose] public section
noncomputable section
namespace FactorWidthTwoPptChannelCompositions.Lits

variable {α : Type} [Enc α]

/-- Needed for the finite sums over `Finset.range 3` in `clauseVarCoef` and `rowDot`. -/
@[fun_prop]
theorem polyTime_sum_range_three {f : α → ℕ → ℤ} (hf : PolyTime fun p : α × ℕ => f p.1 p.2) :
    PolyTime fun a => ∑ r ∈ Finset.range 3, f a r := by
  have h0 : PolyTime fun a => f a 0 := hf.comp' (f := fun a : α => (a, (0 : ℕ))) (by fun_prop)
  have h1 : PolyTime fun a => f a 1 := hf.comp' (f := fun a : α => (a, (1 : ℕ))) (by fun_prop)
  have h2 : PolyTime fun a => f a 2 := hf.comp' (f := fun a : α => (a, (2 : ℕ))) (by fun_prop)
  exact ((h0.int_add h1).int_add h2).congr fun a => by simp [Finset.sum_range_succ]

/-- Needed for `polyTime_yEntryAux`. -/
@[fun_prop]
theorem polyTime_slotVar {l : α → List (ℕ × Bool)} {s : α → ℕ} (hl : PolyTime l)
    (hs : PolyTime s) : PolyTime fun a => slotVar (l a) (s a) := by
  unfold slotVar; with_reducible_and_instances fun_prop

/-- Needed for `polyTime_yEntryAux`. -/
@[fun_prop]
theorem polyTime_slotSgn {l : α → List (ℕ × Bool)} {s : α → ℕ} (hl : PolyTime l)
    (hs : PolyTime s) : PolyTime fun a => slotSgn (l a) (s a) := by
  have hb : PolyTime fun a => ((l a).getD (s a) (0, true)).2 := by
    with_reducible_and_instances fun_prop
  exact PolyTime.ite (PolyTime.decide_coe hb) (PolyTime.const' 1) (PolyTime.const' (-1))

/-- Needed for `polyTime_yEntryAux`. -/
@[fun_prop]
theorem polyTime_coordKind {m x : α → ℕ} (hm : PolyTime m) (hx : PolyTime x) :
    PolyTime fun a => coordKind (m a) (x a) := by
  unfold coordKind; with_reducible_and_instances fun_prop

/-- Needed for `polyTime_yEntryAux`. -/
@[fun_prop]
theorem polyTime_coordIdx {m x : α → ℕ} (hm : PolyTime m) (hx : PolyTime x) :
    PolyTime fun a => coordIdx (m a) (x a) := by
  unfold coordIdx; with_reducible_and_instances fun_prop

/-- Needed for `polyTime_yEntryAux`. -/
@[fun_prop]
theorem polyTime_coordSgn {x : α → ℕ} (hx : PolyTime x) : PolyTime fun a => coordSgn (x a) := by
  unfold coordSgn; with_reducible_and_instances fun_prop

/-- Needed for `polyTime_yEntryAux`. -/
@[fun_prop]
theorem polyTime_clauseVarCoef {l : α → List (ℕ × Bool)} {c v : α → ℕ} (hl : PolyTime l)
    (hc : PolyTime c) (hv : PolyTime v) : PolyTime fun a => clauseVarCoef (l a) (c a) (v a) := by
  unfold clauseVarCoef; with_reducible_and_instances fun_prop

/-- Needed for `polyTime_yEntryAux`. -/
@[fun_prop]
theorem polyTime_pairClauseDot {l : α → List (ℕ × Bool)} {k i c : α → ℕ} {s : α → ℤ}
    (hl : PolyTime l) (hk : PolyTime k) (hi : PolyTime i) (hs : PolyTime s) (hc : PolyTime c) :
    PolyTime fun a => pairClauseDot (l a) (k a) (i a) (s a) (c a) := by
  unfold pairClauseDot; with_reducible_and_instances fun_prop

/-- Needed for `polyTime_yEntryAux`. -/
@[fun_prop]
theorem polyTime_rowDot {l : α → List (ℕ × Bool)} {m x y : α → ℕ} (hl : PolyTime l)
    (hm : PolyTime m) (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => rowDot (l a) (m a) (x a) (y a) := by
  unfold rowDot; with_reducible_and_instances fun_prop

/-- Needed for `polyTime_yEntry` (running time in the proof of Theorem B). -/
theorem polyTime_yEntryAux :
    PolyTime fun p : List (ℕ × Bool) × ℕ × ℕ => yEntry p.1 p.2.1 p.2.2 := by
  have h : PolyTime fun p : List (ℕ × Bool) × ℕ × ℕ =>
      (if p.2.1 ≤ 24 * (p.1.length / 3) ∧ p.2.2 ≤ 24 * (p.1.length / 3) then (1 : ℤ) else 0) +
        12 * ((p.1.length / 3 : ℕ) : ℤ) * rowDot p.1 (p.1.length / 3) p.2.1 p.2.2 := by
    with_reducible_and_instances fun_prop
  refine h.congr fun p => ?_
  simp only [yEntry, Int.natCast_div, Nat.cast_ofNat]

end FactorWidthTwoPptChannelCompositions.Lits
end
end
