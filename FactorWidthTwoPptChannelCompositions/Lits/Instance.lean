/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Reduction.Lits

/-! # The factor-width instance of a literal list

The map of Theorem B (Section 4.3 of the written proof) on literal lists, for a fixed `kmin`:
a list without clauses goes to the zero `1 × 1` matrix with bound `kmin`; otherwise the list is
replaced by `kmin + 1` copies on disjoint variables (`M'` clauses) and goes to `Y_φ` of the copies
with bound `12 M' + 1`. This file defines the map and proves that its bit string is computed in
polynomial time. -/
@[expose] public section
noncomputable section
namespace FactorWidthTwoPptChannelCompositions.Lits

/-- One more than the sum of the variables of a literal list. -/
def varBound (L : List (ℕ × Bool)) : ℕ := (L.map Prod.fst).sum + 1

/-- Needed for the copies `φ^(r)` of Theorem B (disjoint sets of variables). -/
theorem lt_varBound (L : List (ℕ × Bool)) : ∀ l ∈ L, l.1 < varBound L := by
  induction L with
  | nil => simp
  | cons p L ih =>
    intro l hl
    have h := fun h => ih l h
    simp only [varBound, List.map_cons, List.sum_cons] at h ⊢
    rcases List.mem_cons.1 hl with rfl | hl
    · omega
    · have := h hl; omega

/-- The `kmin + 1` copies of the list, the variables of copy `t` shifted by `t * varBound L`. -/
def copiesOf (kmin : ℕ) (L : List (ℕ × Bool)) : List (ℕ × Bool) :=
  litCopies L (varBound L) (kmin + 1)

/-- The factor-width instance of a literal list: `⟨1, 0, kmin⟩` if `L.length / 3 = 0`, and
otherwise `Y_φ` of `copiesOf kmin L`, of order `25 M' + 1`, with bound `12 M' + 1`, where
`M' = (copiesOf kmin L).length / 3`. -/
def fwInst (kmin : ℕ) (L : List (ℕ × Bool)) : FWInstance :=
  if L.length / 3 = 0 then ⟨1, 0, kmin⟩ else
    ⟨25 * ((copiesOf kmin L).length / 3) + 1, yMat (copiesOf kmin L),
      12 * ((copiesOf kmin L).length / 3) + 1⟩

/-- Needed for `polyTime_encFW_fwInst`. -/
theorem polyTime_copiesOf (kmin : ℕ) : PolyTime (copiesOf kmin) := by
  have h : PolyTime fun L : List (ℕ × Bool) => (L, (L.map Prod.fst).sum + 1) := by
    with_reducible_and_instances fun_prop
  exact ((polyTime_litCopies (kmin + 1)).comp'
    (g := fun p : List (ℕ × Bool) × ℕ => litCopies p.1 p.2 (kmin + 1)) h).congr fun _ => rfl

/-- The running-time part of the proof of Theorem B (Section 4.3 of the written proof). -/
theorem polyTime_encFW_fwInst (kmin : ℕ) : PolyTime fun L => encFW (fwInst kmin L) := by
  have hC := polyTime_copiesOf kmin
  have hu : PolyTime fun L => Unary.mk ((copiesOf kmin L).length / 3) := by
    have h : PolyTime fun L =>
        Unary.mk (min ((copiesOf kmin L).length / 3) (copiesOf kmin L).length) := by
      with_reducible_and_instances fun_prop
    exact h.congr fun L => by rw [min_eq_left (Nat.div_le_self _ _)]
  have hn : PolyTime fun L => Unary.mk (25 * ((copiesOf kmin L).length / 3) + 1) := by
    have h25 : PolyTime fun _ : List (ℕ × Bool) => Unary.mk 25 := PolyTime.const' _
    have h1 : PolyTime fun _ : List (ℕ × Bool) => Unary.mk 1 := PolyTime.const' _
    exact PolyTime.mk_add (PolyTime.mk_mul h25 hu) h1
  have hE : PolyTime fun p : List (ℕ × Bool) × ℕ × ℕ =>
      ((yEntry (copiesOf kmin p.1) p.2.1 p.2.2 : ℤ) : ℚ) := by
    have h : PolyTime fun p : List (ℕ × Bool) × ℕ × ℕ => (copiesOf kmin p.1, p.2.1, p.2.2) :=
      PolyTime.pair (hC.comp' (f := fun p : List (ℕ × Bool) × ℕ × ℕ => p.1) PolyTime.id'.fst)
        (PolyTime.snd (f := fun p : List (ℕ × Bool) × ℕ × ℕ => p) PolyTime.id')
    exact PolyTime.ratCastInt (p := fun p : List (ℕ × Bool) × ℕ × ℕ =>
      yEntry (copiesOf kmin p.1) p.2.1 p.2.2) (polyTime_yEntry.comp'
        (g := fun p : List (ℕ × Bool) × ℕ × ℕ => yEntry p.1 p.2.1 p.2.2)
        (f := fun p : List (ℕ × Bool) × ℕ × ℕ => (copiesOf kmin p.1, p.2.1, p.2.2)) h)
  have hM := polyTime_matCode (F := fun L i j => ((yEntry (copiesOf kmin L) i j : ℤ) : ℚ)) hn hE
  have hlen : PolyTime fun L => (copiesOf kmin L).length / 3 := by
    with_reducible_and_instances fun_prop
  have hB : PolyTime fun L : List (ℕ × Bool) =>
      natCode (25 * ((copiesOf kmin L).length / 3) + 1) ++
        matCode (Matrix.of fun i j : Fin (25 * ((copiesOf kmin L).length / 3) + 1) =>
          ((yEntry (copiesOf kmin L) i j : ℤ) : ℚ)) ++
        natCode (12 * ((copiesOf kmin L).length / 3) + 1) := by
    have h1 : PolyTime fun L : List (ℕ × Bool) =>
        natCode (25 * ((copiesOf kmin L).length / 3) + 1) := by
      with_reducible_and_instances fun_prop
    have h2 : PolyTime fun L : List (ℕ × Bool) =>
        natCode (12 * ((copiesOf kmin L).length / 3) + 1) := by
      with_reducible_and_instances fun_prop
    exact (h1.append hM).append h2
  have hd : PolyTime fun L : List (ℕ × Bool) => decide (L.length / 3 = 0) := by
    with_reducible_and_instances fun_prop
  refine (PolyTime.ite hd (PolyTime.const' (encFW ⟨1, 0, kmin⟩)) hB).congr fun L => ?_
  unfold fwInst
  split_ifs <;> rfl

end FactorWidthTwoPptChannelCompositions.Lits
end
end
