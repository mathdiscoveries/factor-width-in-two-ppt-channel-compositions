/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-! # Regrouping sums over ranges

Sums over `range (m n)` regrouped into `n` blocks of length `m`, and the sum over the
`25 M + 1` coordinates of `F(a, u)` regrouped as coordinate `0`, the `12 M` pairs and the `M`
clause coordinates, and further clause by clause: the three slot pairs, the pair of `g` and the
two private pairs of each clause, then the `6 M` dummy pairs. These are the counting steps in the
proofs of Lemmas 4.2 and 4.3(a) and of the copies in Theorem B. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Gap

open Finset

variable {β : Type*} [AddCommMonoid β]

/-- Needed for the clause-by-clause counts and for the copies of Theorem B. -/
theorem sum_range_mul_split (m n : ℕ) (h : ℕ → β) :
    ∑ x ∈ range (m * n), h x = ∑ t ∈ range n, ∑ c ∈ range m, h (m * t + c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- `g (2 j + 1) + g (2 j + 2)`: the sum of `g` over the two coordinates of pair `j`. -/
def pairSum (g : ℕ → β) (j : ℕ) : β := g (2 * j + 1) + g (2 * j + 2)

/-- Needed for the support counts in the proofs of Lemmas 4.2 and 4.3(a). -/
theorem sum_range_pairs (n m : ℕ) (g : ℕ → β) :
    ∑ x ∈ range (2 * n + 1 + m), g x =
      g 0 + ∑ j ∈ range n, pairSum g j + ∑ c ∈ range m, g (2 * n + 1 + c) := by
  rw [sum_range_add, sum_range_succ', sum_range_mul_split]
  simp only [pairSum, sum_range_succ, sum_range_zero, zero_add]
  have : ∀ j, 2 * j + 0 + 1 = 2 * j + 1 ∧ 2 * j + 1 + 1 = 2 * j + 2 := fun j => ⟨rfl, rfl⟩
  simp only [this]
  abel

/-- Needed for the support count in the proof of Lemma 4.3(a). -/
theorem sum_coords (M : ℕ) (g : ℕ → β) :
    ∑ x ∈ range (25 * M + 1), g x =
      g 0 + ∑ c ∈ range M, (pairSum g (3 * c) + pairSum g (3 * c + 1) + pairSum g (3 * c + 2) +
        pairSum g (3 * M + c) + pairSum g (4 * M + 2 * c) + pairSum g (4 * M + 2 * c + 1) +
        g (24 * M + 1 + c)) + ∑ t ∈ range (6 * M), pairSum g (6 * M + t) := by
  have h1 : 25 * M + 1 = 2 * (12 * M) + 1 + M := by ring
  rw [h1, sum_range_pairs]
  have h2 : 12 * M = 3 * M + M + 2 * M + 6 * M := by ring
  rw [h2, sum_range_add, sum_range_add, sum_range_add, sum_range_mul_split 3 M,
    sum_range_mul_split 2 M]
  simp only [sum_range_succ, sum_range_zero, zero_add, sum_add_distrib]
  have e1 : 2 * (3 * M + M + 2 * M + 6 * M) = 24 * M := by ring
  have e2 : 3 * M + M = 4 * M := by ring
  have e3 : 4 * M + 2 * M = 6 * M := by ring
  rw [e1]
  simp only [e2, add_zero]
  simp only [e3, ← add_assoc]
  abel

end FactorWidthTwoPptChannelCompositions.Gap
