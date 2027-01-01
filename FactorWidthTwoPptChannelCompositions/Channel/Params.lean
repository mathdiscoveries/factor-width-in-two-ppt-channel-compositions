/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Channel.Cast
public import FactorWidthTwoPptChannelCompositions.Reduction.Lits

/-! # The parameters of the map of Theorem C

Steps 1–3 and 5 of the map of Theorem C in the written proof, for a literal list `L` and fixed
constants (`Consts`): the `m` copies of `L`, their number of clauses `M`, the order `n = 25 M + 1`,
the bound `y = 144 M + 1` of the diagonal of `Y`, the rational entries `Y_ab / y` of `X̄`, the
integer `T`, `τ = 1/(C₁₃ T)`, `t = τ^(2m+1)`, the index `j = (C₁₃ T)^(2(2m+1)) = t⁻²` of the
approximation `α'` of `α`, `s = c₀/n` and `ν = ε = t⁵/(8 C₁₁)`; the numbers `u < 2 m n` are
decoded into coordinates, which gives the entries of the six rational matrices of the output.
All these are computed in polynomial time. -/
@[expose] public section
noncomputable section
namespace FactorWidthTwoPptChannelCompositions.Channel

open PolyTime

/-- The fixed data of the map besides the seed: a rational `c₀`, natural numbers `κ`, `C₁₁`, `C₁₃`
and `C₆`, and a function `f` computed in polynomial time on unary inputs. `Good` asks in addition
that `C₆` bounds the real constant of the error and that the values of `f` approximate `α`. -/
structure Consts where
  /-- The constant `c₀` of `s = c₀ / n`. -/
  c₀ : ℚ
  /-- The natural number `κ` of the blocks `R^a`. -/
  κ : ℕ
  /-- The constant `C₁₁` of `ν = ε = t⁵/(8 C₁₁)`. -/
  C₁₁ : ℕ
  /-- The constant `C₁₃` of `τ = 1/(C₁₃ T)`. -/
  C₁₃ : ℕ
  /-- A natural number, by `Good` an upper bound of the real constant `C₆` of the error. -/
  C₆ : ℕ
  /-- The function whose values are, by `Good`, the approximations of `α`. -/
  f : ℕ → ℚ
  /-- `f` is computed in polynomial time on unary inputs. -/
  hf : PolyTime fun u : Unary => f u.val

variable (S : Seed) (K : Consts)

/-- `1 +` the sum of the variables of `L`, larger than every variable of `L`. -/
def vBound (L : List (ℕ × Bool)) : ℕ := (L.map Prod.fst).sum + 1

/-- The `m` copies of `L` (step 1 of the map). -/
def copies (L : List (ℕ × Bool)) : List (ℕ × Bool) := litCopies L (vBound L) S.m

/-- The number `M` of clauses of the copies. -/
abbrev mOf (L : List (ℕ × Bool)) : ℕ := (copies S L).length / 3

/-- The order `n = N = 25 M + 1`. -/
abbrev nOf (L : List (ℕ × Bool)) : ℕ := 25 * mOf S L + 1

/-- The bound `y = 144 M + 1` of the diagonal entries of `Y`. -/
def yOf (L : List (ℕ × Bool)) : ℕ := 144 * mOf S L + 1

/-- The entry `X̄_ab = Y_ab / y`. -/
def xQ (L : List (ℕ × Bool)) (a b : ℕ) : ℚ := (yEntry (copies S L) a b : ℚ) / (yOf S L : ℚ)

/-- The integer `T = (81 n² + 1) y n⁴ (C₆ + 1)`. -/
def bigT (L : List (ℕ × Bool)) : ℕ :=
  (81 * nOf S L ^ 2 + 1) * yOf S L * nOf S L ^ 4 * (K.C₆ + 1)

/-- `τ = 1 / (C₁₃ T)` (step 2 of the map). -/
def tauQ (L : List (ℕ × Bool)) : ℚ := 1 / ((K.C₁₃ * bigT S K L : ℕ) : ℚ)

/-- `t = τ^(2m+1)`. -/
def tQ (L : List (ℕ × Bool)) : ℚ := tauQ S K L ^ (2 * S.m + 1)

/-- The index `j = (C₁₃ T)^(2(2m+1))` of the approximation of `α`, so that `t² = 1/j`. -/
def jOf (L : List (ℕ × Bool)) : ℕ := (K.C₁₃ * bigT S K L) ^ (2 * (2 * S.m + 1))

/-- `α' = f j` (step 3 of the map). -/
def alphaQ (L : List (ℕ × Bool)) : ℚ := K.f (jOf S K L)

/-- `s = c₀ / n`. -/
def sQ (L : List (ℕ × Bool)) : ℚ := K.c₀ / (nOf S L : ℚ)

/-- `ν = ε = t⁵ / (8 C₁₁)` (step 5 of the map). -/
def nuQ (L : List (ℕ × Bool)) : ℚ := tQ S K L ^ 5 / (8 * K.C₁₁ : ℚ)

/-- The entry `(u, v)` of `A₁`. -/
def entA1 (L : List (ℕ × Bool)) (u v : ℕ) : ℚ :=
  a1C S (tQ S K L) (sQ S K L) (nuQ S K L) (nOf S L) (decode S (nOf S L) u)
    (decode S (nOf S L) v)

/-- The entry `(u, v)` of `B₁`. -/
def entB1 (L : List (ℕ × Bool)) (u v : ℕ) : ℚ :=
  b1C S (tQ S K L) (sQ S K L) (nuQ S K L) (nOf S L) (decode S (nOf S L) u)
    (decode S (nOf S L) v)

/-- The entry `(u, v)` of `A₂`. -/
def entA2 (L : List (ℕ × Bool)) (u v : ℕ) : ℚ :=
  a2C S (tQ S K L) (sQ S K L) (nuQ S K L) (alphaQ S K L) (nOf S L) K.κ
    (xQ S L (decode S (nOf S L) u).2.1 (decode S (nOf S L) u).2.1)
    (xQ S L (decode S (nOf S L) v).2.1 (decode S (nOf S L) v).2.1)
    (decode S (nOf S L) u) (decode S (nOf S L) v)

/-- The entry `(u, v)` of `B₂`. -/
def entB2 (L : List (ℕ × Bool)) (u v : ℕ) : ℚ :=
  b2C S (tQ S K L) (sQ S K L) (nuQ S K L) (alphaQ S K L) (nOf S L) K.κ
    (xQ S L (decode S (nOf S L) u).2.1 (decode S (nOf S L) u).2.1)
    (xQ S L (decode S (nOf S L) v).2.1 (decode S (nOf S L) v).2.1)
    (xQ S L (decode S (nOf S L) u).2.1 (decode S (nOf S L) v).2.1)
    (decode S (nOf S L) u) (decode S (nOf S L) v)

/-- The output of the map for a list with at least one clause (step 6): the triples
`(A₁, B₁, B₁)` and `(A₂, B₂, B₂)` of order `2 m n` and `k = 12 M + 1`. -/
abbrev mainInst (L : List (ℕ × Bool)) : DOCPairInstance where
  d := 2 * S.m * nOf S L
  A₁ := Matrix.of fun u v => entA1 S K L u v
  B₁ := Matrix.of fun u v => entB1 S K L u v
  C₁ := Matrix.of fun u v => entB1 S K L u v
  A₂ := Matrix.of fun u v => entA2 S K L u v
  B₂ := Matrix.of fun u v => entB2 S K L u v
  C₂ := Matrix.of fun u v => entB2 S K L u v
  k := 12 * mOf S L + 1

/-! ## Polynomial time -/

variable {S K} {α : Type} [Enc α] {L : α → List (ℕ × Bool)}

/-- A fixed power of a unary number; needed for `j`. -/
theorem polyTime_mk_pow {f : α → ℕ} (hf : PolyTime fun a => Unary.mk (f a)) (e : ℕ) :
    PolyTime fun a => Unary.mk (f a ^ e) := by
  induction e with
  | zero => simpa using const' (Unary.mk 1)
  | succ e ih => exact (mk_mul ih hf).congr fun a => by rw [pow_succ]

/-- Polynomial time of the map of Theorem C: the copies (step 1). -/
@[fun_prop]
theorem polyTime_copies (hL : PolyTime L) : PolyTime fun a => copies S (L a) := by
  unfold copies vBound
  exact (polyTime_litCopies S.m).comp' (hL.pair (by with_reducible_and_instances fun_prop))

/-- Polynomial time of the map of Theorem C: `M` (step 1). -/
@[fun_prop]
theorem polyTime_mOf (hL : PolyTime L) : PolyTime fun a => mOf S (L a) := by
  unfold mOf; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: `M` in unary (step 1). -/
theorem polyTime_mk_mOf (hL : PolyTime L) : PolyTime fun a => Unary.mk (mOf S (L a)) := by
  have h := mk_min (polyTime_mOf (S := S) hL) (mk_length (polyTime_copies (S := S) hL))
  refine h.congr fun a => ?_
  congr 1
  exact (min_eq_left (Nat.div_le_self _ _)).symm

/-- Polynomial time of the map of Theorem C: `n` in unary (step 1). -/
theorem polyTime_mk_nOf (hL : PolyTime L) : PolyTime fun a => Unary.mk (nOf S (L a)) := by
  unfold nOf
  exact mk_add (mk_mul (const' _) (polyTime_mk_mOf hL)) (const' _)

/-- Polynomial time of the map of Theorem C: `n` (step 1). -/
@[fun_prop]
theorem polyTime_nOf (hL : PolyTime L) : PolyTime fun a => nOf S (L a) := by
  unfold nOf; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: `y` (step 1). -/
@[fun_prop]
theorem polyTime_yOf (hL : PolyTime L) : PolyTime fun a => yOf S (L a) := by
  unfold yOf; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: the entries of `X̄` (step 1). -/
@[fun_prop]
theorem polyTime_xQ {u v : α → ℕ} (hL : PolyTime L) (hu : PolyTime u) (hv : PolyTime v) :
    PolyTime fun a => xQ S (L a) (u a) (v a) := by
  unfold xQ
  refine rat_div (ratCastInt ?_) (by with_reducible_and_instances fun_prop)
  have h := PolyTime.comp' (g := fun p : List (ℕ × Bool) × ℕ × ℕ => yEntry p.1 p.2.1 p.2.2)
    (f := fun a => (copies S (L a), u a, v a)) polyTime_yEntry
    ((polyTime_copies hL).pair (hu.pair hv))
  exact h

/-- Polynomial time of the map of Theorem C: `T` in unary (step 2). -/
theorem polyTime_mk_bigT (hL : PolyTime L) : PolyTime fun a => Unary.mk (bigT S K (L a)) := by
  unfold bigT yOf
  have hn := polyTime_mk_nOf (S := S) hL
  exact mk_mul (mk_mul (mk_mul (mk_add (mk_mul (const' _) (polyTime_mk_pow hn 2)) (const' _))
    (mk_add (mk_mul (const' _) (polyTime_mk_mOf hL)) (const' _))) (polyTime_mk_pow hn 4))
    (const' _)

/-- Polynomial time of the map of Theorem C: `j` in unary (step 3). -/
theorem polyTime_mk_jOf (hL : PolyTime L) : PolyTime fun a => Unary.mk (jOf S K (L a)) := by
  unfold jOf
  exact polyTime_mk_pow (mk_mul (const' _) (polyTime_mk_bigT hL)) _

/-- Polynomial time of the map of Theorem C: `t` (step 2). -/
@[fun_prop]
theorem polyTime_tQ (hL : PolyTime L) : PolyTime fun a => tQ S K (L a) := by
  unfold tQ tauQ
  exact polyTime_ratPow (rat_div (const' _) (ratCastNat (mul (const' _)
    (val (polyTime_mk_bigT hL))))) _

/-- Polynomial time of the map of Theorem C: `α'` (step 3). -/
@[fun_prop]
theorem polyTime_alphaQ (hL : PolyTime L) : PolyTime fun a => alphaQ S K (L a) := by
  unfold alphaQ
  exact (K.hf.comp' (polyTime_mk_jOf hL)).congr fun a => rfl

/-- Polynomial time of the map of Theorem C: `s`. -/
@[fun_prop]
theorem polyTime_sQ (hL : PolyTime L) : PolyTime fun a => sQ S K (L a) := by
  unfold sQ; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: `ν = ε` (step 5). -/
@[fun_prop]
theorem polyTime_nuQ (hL : PolyTime L) : PolyTime fun a => nuQ S K (L a) := by
  unfold nuQ; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: the numbering of the coordinates (step 6). -/
@[fun_prop]
theorem polyTime_decode {n u : α → ℕ} (hn : PolyTime n) (hu : PolyTime u) :
    PolyTime fun a => decode S (n a) (u a) := by
  unfold decode; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: the entries of `A₁` (step 6). -/
theorem polyTime_entA1 : PolyTime fun p : List (ℕ × Bool) × ℕ × ℕ => entA1 S K p.1 p.2.1 p.2.2 := by
  unfold entA1
  exact polyTime_a1C (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)

/-- Polynomial time of the map of Theorem C: the entries of `B₁` (step 6). -/
theorem polyTime_entB1 : PolyTime fun p : List (ℕ × Bool) × ℕ × ℕ => entB1 S K p.1 p.2.1 p.2.2 := by
  unfold entB1
  exact polyTime_b1C (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)

/-- Polynomial time of the map of Theorem C: the entries of `A₂` (step 6). -/
theorem polyTime_entA2 : PolyTime fun p : List (ℕ × Bool) × ℕ × ℕ => entA2 S K p.1 p.2.1 p.2.2 := by
  unfold entA2
  exact polyTime_a2C (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- Polynomial time of the map of Theorem C: the entries of `B₂` (step 6). -/
theorem polyTime_entB2 : PolyTime fun p : List (ℕ × Bool) × ℕ × ℕ => entB2 S K p.1 p.2.1 p.2.2 := by
  unfold entB2
  exact polyTime_b2C (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- The bit string of the output for a list with at least one clause is computed in polynomial
time. -/
theorem polyTime_encDOCPair_mainInst :
    PolyTime fun L : List (ℕ × Bool) => encDOCPair (mainInst S K L) := by
  have hd : PolyTime fun L : List (ℕ × Bool) => Unary.mk (2 * S.m * nOf S L) :=
    mk_mul (const' _) (polyTime_mk_nOf id')
  have h1 := polyTime_matCode (F := fun L u v => entA1 S K L u v) hd
    (polyTime_entA1 (S := S) (K := K))
  have h2 := polyTime_matCode (F := fun L u v => entB1 S K L u v) hd
    (polyTime_entB1 (S := S) (K := K))
  have h3 := polyTime_matCode (F := fun L u v => entA2 S K L u v) hd
    (polyTime_entA2 (S := S) (K := K))
  have h4 := polyTime_matCode (F := fun L u v => entB2 S K L u v) hd
    (polyTime_entB2 (S := S) (K := K))
  unfold encDOCPair mainInst
  exact append (append (append (append (append (append (append
    (PolyTime.natCode (val hd)) h1) h2) h2) h3) h4) h4)
    (PolyTime.natCode (by with_reducible_and_instances fun_prop))

end FactorWidthTwoPptChannelCompositions.Channel
