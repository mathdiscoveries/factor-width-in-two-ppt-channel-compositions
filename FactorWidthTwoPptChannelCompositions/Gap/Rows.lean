/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Gap.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-! # The rows of `R`

The index set `I` of Section 4.2 of the written proof, as a finite set of pairs of naturals:
`(0, j)` for the variable `j` of a slot, `(1, 0)` for `g`, `(2, p)` for the private index `p`
and `(3, t)` for the dummy `t`. The row `R_x` of `R` at coordinate `x` is a function on these
pairs; a pair coordinate has a single nonzero entry `±1` at its index, and a clause coordinate has
the row `C_c`. We prove `⟨R_x, R_y⟩ = rowDot L M x y` for the `25 M + 1` coordinates, so that
`yEntry L x y = f_x f_y + 12 M ⟨R_x, R_y⟩`, and compute the coordinates of `F(a, u)`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Gap

open Finset

/-- The pair `(coordKind M x - 1, j)`, with `j = slotVar L (coordIdx M x)` if `x` is a slot
coordinate and `j = coordIdx M x` otherwise. For a pair coordinate it is the index in `I` that the
coordinate carries: `(0, j)` with `j` the variable of the slot for a slot pair, `(1, 0)` for a pair
of `g`, `(2, p)` for the private index `p` and `(3, t)` for the dummy `t`. -/
def pairIdx (L : List (ℕ × Bool)) (M x : ℕ) : ℕ × ℕ :=
  (coordKind M x - 1, if coordKind M x = 1 then slotVar L (coordIdx M x) else coordIdx M x)

/-- The row `C_c ∈ ℤ^I` of clause `c`: the signed variables of its three slots, `g` and its two
private indices `2 c`, `2 c + 1`. -/
def clauseRow (L : List (ℕ × Bool)) (c : ℕ) (i : ℕ × ℕ) : ℤ :=
  (∑ r ∈ range 3, if i = (0, slotVar L (3 * c + r)) then slotSgn L (3 * c + r) else 0) +
    (if i = (1, 0) then 1 else 0) + (if i = (2, 2 * c) then 1 else 0) +
    (if i = (2, 2 * c + 1) then 1 else 0)

/-- The row `R_x` of `R` at coordinate `x`: zero at coordinate `0`, `C_c` at the coordinate of
clause `c`, and `coordSgn x` at the index `pairIdx L M x` (zero elsewhere) at a pair coordinate. -/
def rowVal (L : List (ℕ × Bool)) (M x : ℕ) (i : ℕ × ℕ) : ℤ :=
  if coordKind M x = 0 then 0
  else if coordKind M x = 5 then clauseRow L (coordIdx M x) i
  else if i = pairIdx L M x then coordSgn x else 0

/-- The index set `I`: the variables of the `3 M` slots, `g`, the `2 M` private indices and the
`6 M` dummies. -/
def idxSet (L : List (ℕ × Bool)) (M : ℕ) : Finset (ℕ × ℕ) :=
  (range (3 * M)).image (fun s => (0, slotVar L s)) ∪ {(1, 0)} ∪
    (range (2 * M)).image (fun p => (2, p)) ∪ (range (6 * M)).image (fun t => (3, t))

/-- The vector `f = F(1, 0)`: `1` at the coordinates up to `24 M`, `0` at the clause
coordinates. -/
def fVal (M x : ℕ) : ℤ := if x ≤ 24 * M then 1 else 0

variable (L : List (ℕ × Bool)) (M : ℕ)

/-! ## Coordinates -/

/-- Section 4.2 of the written proof, the numbering of the coordinates. -/
theorem coordKind_cases (x : ℕ) : coordKind M x = 0 ∨ coordKind M x = 1 ∨ coordKind M x = 2 ∨
    coordKind M x = 3 ∨ coordKind M x = 4 ∨ coordKind M x = 5 := by
  unfold coordKind; split_ifs <;> simp

/-- Section 4.2 of the written proof, the numbering of the coordinates. -/
theorem coordIdx_lt (x : ℕ) (hx : x < 25 * M + 1) :
    (coordKind M x = 1 → coordIdx M x < 3 * M) ∧ (coordKind M x = 2 → coordIdx M x = 0) ∧
    (coordKind M x = 3 → coordIdx M x < 2 * M) ∧ (coordKind M x = 4 → coordIdx M x < 6 * M) ∧
    (coordKind M x = 5 → coordIdx M x < M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> unfold coordKind at h <;> unfold coordIdx <;>
    split_ifs at h ⊢ <;> omega

/-- Proof of Lemma 4.2, used for `L - h ≥ 0`. -/
theorem card_idxSet_le : (idxSet L M).card ≤ 11 * M + 1 := by
  unfold idxSet
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _).trans ?_
  have h1 := card_image_le (s := range (3 * M)) (f := fun s => ((0 : ℕ), slotVar L s))
  have h2 := card_image_le (s := range (2 * M)) (f := fun p => ((2 : ℕ), p))
  have h3 := card_image_le (s := range (6 * M)) (f := fun t => ((3 : ℕ), t))
  simp only [card_range, card_singleton] at h1 h2 h3 ⊢
  omega

/-- Section 4.2 of the written proof, the index set `I`. -/
theorem slot_mem_idxSet (s : ℕ) (hs : s < 3 * M) : ((0 : ℕ), slotVar L s) ∈ idxSet L M := by
  unfold idxSet; simp only [mem_union, mem_image, mem_range]; left; left; left; exact ⟨s, hs, rfl⟩

/-- Section 4.2 of the written proof, the index set `I`. -/
theorem g_mem_idxSet : ((1 : ℕ), (0 : ℕ)) ∈ idxSet L M := by
  unfold idxSet; simp

/-- Section 4.2 of the written proof, the index set `I`. -/
theorem priv_mem_idxSet (p : ℕ) (hp : p < 2 * M) : ((2 : ℕ), p) ∈ idxSet L M := by
  unfold idxSet; simp only [mem_union, mem_image, mem_range]; left; right; exact ⟨p, hp, rfl⟩

/-- Section 4.2 of the written proof, the index set `I`. -/
theorem dummy_mem_idxSet (t : ℕ) (ht : t < 6 * M) : ((3 : ℕ), t) ∈ idxSet L M := by
  unfold idxSet; simp only [mem_union, mem_image, mem_range]; right; exact ⟨t, ht, rfl⟩

/-- Section 4.2 of the written proof, the index set `I`. -/
theorem pairIdx_mem (x : ℕ) (hx : x < 25 * M + 1) (h1 : coordKind M x ≠ 0)
    (h5 : coordKind M x ≠ 5) : pairIdx L M x ∈ idxSet L M := by
  obtain ⟨k1, k2, k3, k4, -⟩ := coordIdx_lt M x hx
  unfold pairIdx
  rcases coordKind_cases M x with h | h | h | h | h | h
  · exact absurd h h1
  · rw [h]; exact slot_mem_idxSet L M _ (k1 h)
  · rw [h, k2 h]; exact g_mem_idxSet L M
  · rw [h]; exact priv_mem_idxSet L M _ (k3 h)
  · rw [h]; exact dummy_mem_idxSet L M _ (k4 h)
  · exact absurd h h5

/-! ## Sums against a single entry and against a clause row -/

/-- Needed for the rows of `R` (Section 4.2 of the written proof). -/
theorem sum_ite_single (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) (hp : p ∈ S) (a : ℤ)
    {β : Type*} [CommRing β] (g : ℕ × ℕ → β) :
    ∑ i ∈ S, ((if i = p then a else 0 : ℤ) : β) * g i = (a : β) * g p := by
  simp only [apply_ite (fun z : ℤ => (z : β)), Int.cast_zero, ite_mul, zero_mul]
  rw [sum_ite_eq' S p, ite_eq_left hp]

/-- Section 4.2 of the written proof, the coordinates of `C u`. -/
theorem sum_clauseRow (c : ℕ) (hc : c < M) {β : Type*} [CommRing β] (g : ℕ × ℕ → β) :
    ∑ i ∈ idxSet L M, (clauseRow L c i : β) * g i =
      (∑ r ∈ range 3, (slotSgn L (3 * c + r) : β) * g (0, slotVar L (3 * c + r))) +
        g (1, 0) + g (2, 2 * c) + g (2, 2 * c + 1) := by
  simp only [clauseRow, Int.cast_add, add_mul, sum_add_distrib, Int.cast_sum, sum_mul]
  rw [sum_comm]
  rw [sum_ite_single _ _ (g_mem_idxSet L M), sum_ite_single _ _ (priv_mem_idxSet L M _ (by omega)),
    sum_ite_single _ _ (priv_mem_idxSet L M _ (by omega))]
  simp only [Int.cast_one, one_mul]
  congr 3
  refine sum_congr rfl fun r hr => ?_
  rw [sum_ite_single _ _ (slot_mem_idxSet L M _ (by simp at hr; omega))]

/-- Section 4.2 of the written proof, the pair coordinates of `R u`. -/
theorem sum_rowVal_pair (x : ℕ) (hx : x < 25 * M + 1) (h0 : coordKind M x ≠ 0)
    (h5 : coordKind M x ≠ 5) {β : Type*} [CommRing β] (g : ℕ × ℕ → β) :
    ∑ i ∈ idxSet L M, (rowVal L M x i : β) * g i = (coordSgn x : β) * g (pairIdx L M x) := by
  simp only [rowVal, ite_eq_right h0, ite_eq_right h5]
  exact sum_ite_single _ _ (pairIdx_mem L M x hx h0 h5) _ g

/-- Section 4.2 of the written proof, the clause coordinates of `R u`. -/
theorem sum_rowVal_clause (x : ℕ) (hx : x < 25 * M + 1) (h5 : coordKind M x = 5)
    {β : Type*} [CommRing β] (g : ℕ × ℕ → β) :
    ∑ i ∈ idxSet L M, (rowVal L M x i : β) * g i =
      (∑ r ∈ range 3, (slotSgn L (3 * coordIdx M x + r) : β) *
        g (0, slotVar L (3 * coordIdx M x + r))) + g (1, 0) + g (2, 2 * coordIdx M x) +
        g (2, 2 * coordIdx M x + 1) := by
  simp only [rowVal, h5]
  exact sum_clauseRow L M _ ((coordIdx_lt M x hx).2.2.2.2 h5) g

/-- Section 4.2 of the written proof, row `0` of `R`. -/
theorem rowVal_kind0 (x : ℕ) (h0 : coordKind M x = 0) (i : ℕ × ℕ) : rowVal L M x i = 0 := by
  simp [rowVal, h0]

/-! ## The Gram identity -/

/-- Needed for the Gram identity of Section 4.2 of the written proof. -/
theorem clauseRow_pairIdx (x : ℕ) (hx : x < 25 * M + 1) (h0 : coordKind M x ≠ 0)
    (h5 : coordKind M x ≠ 5) (c : ℕ) :
    coordSgn x * clauseRow L c (pairIdx L M x) =
      pairClauseDot L (coordKind M x) (coordIdx M x) (coordSgn x) c := by
  obtain ⟨-, k2, -, -, -⟩ := coordIdx_lt M x hx
  unfold pairClauseDot pairIdx
  congr 1
  rcases coordKind_cases M x with h | h | h | h | h | h
  · exact absurd h h0
  · simp [h, clauseRow, clauseVarCoef, eq_comm]
  · simp [h, k2 h, clauseRow]
  · simp only [h, clauseRow]
    simp
    split_ifs <;> omega
  · simp [h, clauseRow]
  · exact absurd h h5

/-- Section 4.2 of the written proof, the Gram identity behind `Y_φ = f fᵀ + L R Rᵀ`. -/
theorem rowDot_eq_sum (x y : ℕ) (hx : x < 25 * M + 1) (hy : y < 25 * M + 1) :
    rowDot L M x y = ∑ i ∈ idxSet L M, rowVal L M x i * rowVal L M y i := by
  have cx := coordIdx_lt M x hx
  have cy := coordIdx_lt M y hy
  by_cases hx0 : coordKind M x = 0
  · simp [rowDot, hx0, rowVal_kind0 L M x hx0]
  by_cases hy0 : coordKind M y = 0
  · simp [rowDot, hy0, rowVal_kind0 L M y hy0]
  have hs := fun h => sum_rowVal_pair L M x hx hx0 h (β := ℤ) (rowVal L M y)
  have hs' := fun h => sum_rowVal_pair L M y hy hy0 h (β := ℤ) (rowVal L M x)
  have hc := fun h => sum_rowVal_clause L M x hx h (β := ℤ) (rowVal L M y)
  simp only [Int.cast_id] at hs hs' hc
  have h50 : ((5 : ℕ) = 0) ↔ False := by decide
  by_cases hx5 : coordKind M x = 5
  · by_cases hy5 : coordKind M y = 5
    · rw [hc hx5]
      simp only [rowVal, hy5, h50, ite_false, ite_true]
      simp only [rowDot, hx5, hy5, h50, or_self, ite_false, and_self, ite_true]
      have e1 : ∀ v, clauseRow L (coordIdx M y) (0, v) = ∑ r ∈ range 3,
          if v = slotVar L (3 * coordIdx M y + r) then slotSgn L (3 * coordIdx M y + r)
            else 0 := fun v => by simp [clauseRow]
      have e2 : clauseRow L (coordIdx M y) (1, 0) = 1 := by simp [clauseRow]
      have e3 : ∀ p, clauseRow L (coordIdx M y) (2, p) =
          if p / 2 = coordIdx M y then 1 else 0 := fun p => by
        simp only [clauseRow]; simp; split_ifs <;> omega
      rw [e2, e3, e3]
      simp only [e1, mul_sum, mul_ite, mul_zero]
      have : (2 * coordIdx M x / 2 = coordIdx M y) = (coordIdx M x = coordIdx M y) := by
        apply propext; omega
      have h' : ((2 * coordIdx M x + 1) / 2 = coordIdx M y) = (coordIdx M x = coordIdx M y) := by
        apply propext; omega
      simp only [this, h']
      split_ifs <;> ring
    · simp_rw [mul_comm (rowVal L M x _ : ℤ)]
      rw [hs' hy5]
      simp only [rowVal, hx5, h50, ite_false, ite_true]
      simp only [rowDot, hy0, hx5, hy5, h50, or_false, ite_false, and_false, ite_true]
      rw [← clauseRow_pairIdx L M y hy hy0 hy5]
  · rw [hs hx5]
    by_cases hy5 : coordKind M y = 5
    · simp only [rowVal, hy5, h50, ite_false, ite_true]
      simp only [rowDot, hx0, hx5, hy5, h50, or_false, ite_false, false_and, ite_true]
      rw [clauseRow_pairIdx L M x hx hx0 hx5]
    · simp only [rowVal, hy0, hy5, ite_false]
      simp only [rowDot, hx0, hy0, hx5, hy5, or_self, ite_false, false_and]
      obtain ⟨k1, k2, k3, k4, -⟩ := cx
      obtain ⟨l1, l2, l3, l4, -⟩ := cy
      unfold pairIdx
      rcases coordKind_cases M x with h | h | h | h | h | h <;>
        rcases coordKind_cases M y with h' | h' | h' | h' | h' | h' <;>
        simp_all

/-! ## Particular coordinates -/

/-- Section 4.2 of the written proof, the numbering of the coordinates. -/
theorem coordKind_range (x : ℕ) :
    (coordKind M x = 0 → x = 0) ∧ (coordKind M x = 1 → 1 ≤ x ∧ x ≤ 6 * M) ∧
    (coordKind M x = 2 → 6 * M < x ∧ x ≤ 8 * M) ∧
    (coordKind M x = 3 → 8 * M < x ∧ x ≤ 12 * M ∧ coordIdx M x = (x - 1 - 8 * M) / 2) ∧
    (coordKind M x = 4 → 12 * M < x ∧ x ≤ 24 * M ∧ coordIdx M x = (x - 1 - 12 * M) / 2) ∧
    (coordKind M x = 5 → 24 * M < x ∧ coordIdx M x = x - 1 - 24 * M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> unfold coordKind at h <;>
    (try unfold coordIdx) <;> split_ifs at h ⊢ <;> omega

/-- Section 4.2 of the written proof, the numbering of the coordinates. -/
theorem kind_of (x : ℕ) :
    (1 ≤ x → x ≤ 6 * M → coordKind M x = 1 ∧ coordIdx M x = (x - 1) / 2) ∧
    (6 * M < x → x ≤ 8 * M → coordKind M x = 2 ∧ coordIdx M x = 0) ∧
    (8 * M < x → x ≤ 12 * M → coordKind M x = 3 ∧ coordIdx M x = (x - 1 - 8 * M) / 2) ∧
    (12 * M < x → x ≤ 24 * M → coordKind M x = 4 ∧ coordIdx M x = (x - 1 - 12 * M) / 2) ∧
    (24 * M < x → coordKind M x = 5 ∧ coordIdx M x = x - 1 - 24 * M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> unfold coordKind coordIdx <;> split_ifs <;> omega

/-- Section 4.2 of the written proof, the numbering of the coordinates. -/
theorem pair_coords (j : ℕ) (hj : j < 12 * M) :
    coordKind M (2 * j + 1) ≠ 0 ∧ coordKind M (2 * j + 1) ≠ 5 ∧
    coordKind M (2 * j + 2) = coordKind M (2 * j + 1) ∧
    pairIdx L M (2 * j + 2) = pairIdx L M (2 * j + 1) ∧
    coordSgn (2 * j + 1) = 1 ∧ coordSgn (2 * j + 2) = -1 := by
  obtain ⟨k1, k2, k3, k4, -⟩ := kind_of M (2 * j + 1)
  obtain ⟨l1, l2, l3, l4, -⟩ := kind_of M (2 * j + 2)
  have h : (coordKind M (2 * j + 1) = 1 ∨ coordKind M (2 * j + 1) = 2 ∨
      coordKind M (2 * j + 1) = 3 ∨ coordKind M (2 * j + 1) = 4) ∧
      coordKind M (2 * j + 2) = coordKind M (2 * j + 1) ∧
      coordIdx M (2 * j + 2) = coordIdx M (2 * j + 1) := by
    by_cases a1 : 2 * j + 2 ≤ 6 * M
    · rw [(k1 (by omega) (by omega)).1, (l1 (by omega) a1).1, (k1 (by omega) (by omega)).2,
        (l1 (by omega) a1).2]; omega
    by_cases a2 : 2 * j + 2 ≤ 8 * M
    · rw [(k2 (by omega) (by omega)).1, (l2 (by omega) a2).1, (k2 (by omega) (by omega)).2,
        (l2 (by omega) a2).2]; omega
    by_cases a3 : 2 * j + 2 ≤ 12 * M
    · rw [(k3 (by omega) (by omega)).1, (l3 (by omega) a3).1, (k3 (by omega) (by omega)).2,
        (l3 (by omega) a3).2]; omega
    · rw [(k4 (by omega) (by omega)).1, (l4 (by omega) (by omega)).1,
        (k4 (by omega) (by omega)).2, (l4 (by omega) (by omega)).2]; omega
  obtain ⟨hk1, hk, hi⟩ := h
  refine ⟨by omega, by omega, hk, ?_, ?_, ?_⟩
  · unfold pairIdx; rw [hk, hi]
  · unfold coordSgn; rw [ite_eq_left (by omega)]
  · unfold coordSgn; rw [ite_eq_right (by omega)]

/-- Section 4.2 of the written proof, the numbering of the coordinates. -/
theorem pairIdx_slot (s : ℕ) (hs : s < 3 * M) :
    pairIdx L M (2 * s + 1) = (0, slotVar L s) := by
  obtain ⟨hk, hi⟩ := (kind_of M (2 * s + 1)).1 (by omega) (by omega)
  simp [pairIdx, hk, hi]

/-- Section 4.2 of the written proof, the numbering of the coordinates. -/
theorem pairIdx_g (c : ℕ) (hc : c < M) : pairIdx L M (2 * (3 * M + c) + 1) = (1, 0) := by
  obtain ⟨hk, hi⟩ := (kind_of M (2 * (3 * M + c) + 1)).2.1 (by omega) (by omega)
  simp [pairIdx, hk, hi]

/-- Section 4.2 of the written proof, the numbering of the coordinates. -/
theorem pairIdx_priv (p : ℕ) (hp : p < 2 * M) : pairIdx L M (2 * (4 * M + p) + 1) = (2, p) := by
  obtain ⟨hk, hi⟩ := (kind_of M (2 * (4 * M + p) + 1)).2.2.1 (by omega) (by omega)
  simp only [pairIdx, hk, hi]
  simp only [show (2 * (4 * M + p) + 1 - 1 - 8 * M) / 2 = p by omega]
  rfl

/-- Section 4.2 of the written proof, the numbering of the coordinates. -/
theorem clause_coord (c : ℕ) :
    coordKind M (24 * M + 1 + c) = 5 ∧ coordIdx M (24 * M + 1 + c) = c := by
  obtain ⟨hk, hi⟩ := (kind_of M (24 * M + 1 + c)).2.2.2.2 (by omega)
  exact ⟨hk, by omega⟩

/-- The coordinates `8 M + 2 p + 1`, `8 M + 2 p + 2` for a private index `(2, p)`, the coordinates
`12 M + 2 t + 1`, `12 M + 2 t + 2` for a dummy `(3, t)`, and no coordinate for the other indices:
the pair coordinates outside the slot pairs and the pairs of `g` where the column of `i` can be
nonzero. -/
def extraCoords (M : ℕ) (i : ℕ × ℕ) : Finset ℕ :=
  if i.1 = 2 then {8 * M + 2 * i.2 + 1, 8 * M + 2 * i.2 + 2}
  else if i.1 = 3 then {12 * M + 2 * i.2 + 1, 12 * M + 2 * i.2 + 2} else ∅

/-- Proof of Lemma 4.2, the support bound for `R (σ_i e_i - σ_j e_j)`. -/
theorem card_extraCoords_le (i : ℕ × ℕ) : (extraCoords M i).card ≤ 2 := by
  unfold extraCoords
  split_ifs
  · exact card_le_two
  · exact card_le_two
  · simp

/-- Proof of Lemma 4.2, the support bound for `R (σ_i e_i - σ_j e_j)`. -/
theorem rowVal_support (x : ℕ) (hx : x < 25 * M + 1) (i : ℕ × ℕ) (h : rowVal L M x i ≠ 0) :
    x ∈ Icc 1 (8 * M) ∪ Icc (24 * M + 1) (25 * M) ∪ extraCoords M i := by
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := coordKind_range M x
  simp only [mem_union, mem_Icc]
  rcases coordKind_cases M x with hk | hk | hk | hk | hk | hk
  · exact absurd (rowVal_kind0 L M x hk i) h
  · have := r1 hk; omega
  · have := r2 hk; omega
  · right
    have := r3 hk
    have hi : i = pairIdx L M x := by
      by_contra hne
      simp [rowVal, hk, hne] at h
    simp only [pairIdx, hk] at hi
    subst hi
    simp [extraCoords]
    omega
  · right
    have := r4 hk
    have hi : i = pairIdx L M x := by
      by_contra hne
      simp [rowVal, hk, hne] at h
    simp only [pairIdx, hk] at hi
    subst hi
    simp [extraCoords]
    omega
  · have := r5 hk; omega

/-! ## The entries of `Y_φ` -/

/-- Section 4.2 of the written proof, `Y_φ = f fᵀ + L R Rᵀ` with `L = 12 M`. -/
theorem yEntry_eq_sum (x y : ℕ) (hx : x < 25 * (L.length / 3) + 1)
    (hy : y < 25 * (L.length / 3) + 1) :
    yEntry L x y = fVal (L.length / 3) x * fVal (L.length / 3) y +
      12 * ((L.length / 3 : ℕ) : ℤ) * ∑ i ∈ idxSet L (L.length / 3),
        rowVal L (L.length / 3) x i * rowVal L (L.length / 3) y i := by
  rw [yEntry, rowDot_eq_sum L _ x y hx hy, Int.natCast_div]
  congr 1
  simp only [fVal]
  split_ifs <;> simp_all

end FactorWidthTwoPptChannelCompositions.Gap
