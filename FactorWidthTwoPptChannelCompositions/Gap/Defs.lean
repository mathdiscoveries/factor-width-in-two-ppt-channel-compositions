/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Defs

/-! # The matrix `Y_φ` of a formula

Section 4.2 of the written proof, written out for a list `L` of literals: slot `3 c + r` holds the
variable and the sign of the `r`-th literal of clause `c`, and `M = L.length / 3` is the number of
clauses. The index set `I` of the written proof consists of the variables, an index `g`, two private
indices `(c, 1)`, `(c, 2)` for each clause (here `2 c` and `2 c + 1`) and `6 M` dummies. The
`25 M + 1` coordinates of `F(a, u)` are numbered as follows: `0` is `a`; the coordinates
`1, …, 6 M` are the pairs `(a + u_i, a - u_i)` of the slots, one pair per slot, with `i` the variable
of the slot; then `M` pairs for `g`, one pair for each private index and one for each dummy; and last
the `M` coordinates `(C u)_c`. Then `Y_φ = f fᵀ + 12 M R Rᵀ` has the entry
`f_x f_y + 12 M ⟨R_x, R_y⟩`, where `f_x = 1` except at the clause coordinates and `R_x` is the row of
`R` at `x`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions

/-- The literals of a formula, three per clause, as pairs (variable, sign). -/
def litList (φ : E3CNF) : List (ℕ × Bool) :=
  φ.clauses.flatMap fun c => [((c 0).1.val, (c 0).2), ((c 1).1.val, (c 1).2),
    ((c 2).1.val, (c 2).2)]

/-- The variable of slot `s`. -/
def slotVar (L : List (ℕ × Bool)) (s : ℕ) : ℕ := (L.getD s (0, true)).1

/-- The sign of slot `s`: `1` for a variable, `-1` for a negated variable. -/
def slotSgn (L : List (ℕ × Bool)) (s : ℕ) : ℤ := if (L.getD s (0, true)).2 then 1 else -1

/-- Whether the assignment `σ` makes a literal of clause `c` true. -/
def litSat (L : List (ℕ × Bool)) (σ : ℕ → Bool) (c : ℕ) : Bool :=
  (List.range 3).any fun r =>
    σ (L.getD (3 * c + r) (0, true)).1 == (L.getD (3 * c + r) (0, true)).2

/-- Some assignment makes a literal of every clause true. -/
def LitSatisfiable (L : List (ℕ × Bool)) : Prop :=
  ∃ σ : ℕ → Bool, ∀ c < L.length / 3, litSat L σ c = true

/-- There is at least one clause, and every assignment makes at most `15/16` of the clauses
true. -/
def LitNo (L : List (ℕ × Bool)) : Prop :=
  1 ≤ L.length / 3 ∧ ∀ σ : ℕ → Bool,
    16 * ((List.range (L.length / 3)).filter fun c => litSat L σ c).length ≤
      15 * (L.length / 3)

/-- `r` copies of the literal list, the variables of copy `t` shifted by `t V`. -/
def litCopies (L : List (ℕ × Bool)) (V r : ℕ) : List (ℕ × Bool) :=
  (List.range r).flatMap fun t => L.map fun l => (l.1 + t * V, l.2)

/-- The kind of coordinate `x`: `0` for coordinate `0`, `1` for a pair of a slot, `2` for a pair
of `g`, `3` for a pair of a private index, `4` for a pair of a dummy, `5` for a clause. -/
def coordKind (M x : ℕ) : ℕ :=
  if x = 0 then 0 else if x ≤ 6 * M then 1 else if x ≤ 8 * M then 2
  else if x ≤ 12 * M then 3 else if x ≤ 24 * M then 4 else 5

/-- The slot, private index, dummy or clause of coordinate `x` (`0` for the others). -/
def coordIdx (M x : ℕ) : ℕ :=
  if x = 0 then 0 else if x ≤ 6 * M then (x - 1) / 2 else if x ≤ 8 * M then 0
  else if x ≤ 12 * M then (x - 1 - 8 * M) / 2 else if x ≤ 24 * M then (x - 1 - 12 * M) / 2
  else x - 1 - 24 * M

/-- The sign of a pair coordinate: `1` for `a + u_i`, `-1` for `a - u_i`. -/
def coordSgn (x : ℕ) : ℤ := if (x - 1) % 2 = 0 then 1 else -1

/-- The coefficient of the variable `v` in the row `C_c`. -/
def clauseVarCoef (L : List (ℕ × Bool)) (c v : ℕ) : ℤ :=
  ∑ r ∈ Finset.range 3, if slotVar L (3 * c + r) = v then slotSgn L (3 * c + r) else 0

/-- The inner product of the row of a pair coordinate (kind `k`, index `i`, sign `σ`) with the row
`C_c` of clause `c`. -/
def pairClauseDot (L : List (ℕ × Bool)) (k i : ℕ) (σ : ℤ) (c : ℕ) : ℤ :=
  σ * (if k = 1 then clauseVarCoef L c (slotVar L i) else if k = 2 then 1
    else if k = 3 then (if i / 2 = c then 1 else 0) else 0)

/-- The inner product `⟨R_x, R_y⟩` of two rows of `R`. -/
def rowDot (L : List (ℕ × Bool)) (M x y : ℕ) : ℤ :=
  if coordKind M x = 0 ∨ coordKind M y = 0 then 0
  else if coordKind M x = 5 ∧ coordKind M y = 5 then
    (∑ r ∈ Finset.range 3, ∑ r' ∈ Finset.range 3,
      if slotVar L (3 * coordIdx M x + r) = slotVar L (3 * coordIdx M y + r') then
        slotSgn L (3 * coordIdx M x + r) * slotSgn L (3 * coordIdx M y + r') else 0) +
      1 + (if coordIdx M x = coordIdx M y then 2 else 0)
  else if coordKind M x = 5 then pairClauseDot L (coordKind M y) (coordIdx M y) (coordSgn y)
    (coordIdx M x)
  else if coordKind M y = 5 then pairClauseDot L (coordKind M x) (coordIdx M x) (coordSgn x)
    (coordIdx M y)
  else if coordKind M x = coordKind M y then
    coordSgn x * coordSgn y *
      (if coordKind M x = 1 then (if slotVar L (coordIdx M x) = slotVar L (coordIdx M y) then 1
        else 0)
      else if coordKind M x = 2 then 1 else if coordIdx M x = coordIdx M y then 1 else 0)
  else 0

/-- The entry `(x, y)` of `Y_φ = f fᵀ + 12 M R Rᵀ`, with `M = L.length / 3`. -/
def yEntry (L : List (ℕ × Bool)) (x y : ℕ) : ℤ :=
  (if x ≤ 24 * (L.length / 3) ∧ y ≤ 24 * (L.length / 3) then 1 else 0) +
    12 * (L.length / 3 : ℤ) * rowDot L (L.length / 3) x y

/-- The integer matrix `Y_φ` of order `25 M + 1`, as a rational matrix. -/
def yMat (L : List (ℕ × Bool)) :
    Matrix (Fin (25 * (L.length / 3) + 1)) (Fin (25 * (L.length / 3) + 1)) ℚ :=
  Matrix.of fun x y => (yEntry L x y : ℚ)

end FactorWidthTwoPptChannelCompositions
