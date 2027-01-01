/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Channel.Tables
public import FactorWidthTwoPptChannelCompositions.Channel.Sqrt

/-! # The rational entries of the two channel triples

Steps 4–6 of the map of Theorem C in the written proof, written out entry by entry. A coordinate
is coded by `(aux, a, i)`: `aux = false` for the main coordinate `(a, i)` and `aux = true` for the
auxiliary coordinate `(a, i)'`. With the rationals `t`, `s`, `ν = ε`, `α'`, the order `n`, the
natural number `κ` and the entries `X̄_aa`, `X̄_bb`, `X̄_ab` of the blocks `a`, `b` of the row
and the column, this file defines the column sums `c_j` of `Â`, the filters `g`, the sums `f_j`,
the filters `g'`, the entries of `Â`, `L̂`, `D̂`, `Ê`, and the entries of the four matrices `A₁`, `B₁`,
`A₂`, `B₂` of Lemma 3.4, and proves that they are computed in polynomial time. -/
@[expose] public section
noncomputable section
namespace FactorWidthTwoPptChannelCompositions.Channel

open PolyTime

variable (S : Seed)

/-- A coordinate `(aux, a, i)`: auxiliary flag, block and seed index. -/
abbrev Code (m : ℕ) : Type := Bool × ℕ × Fin m

/-- The column sum `c_(b,j) = ∑_i t ^ a_ij + (n - 1) [j = p] s` of `Â` on a main column. -/
def cMain (t s : ℚ) (n : ℕ) (j : Fin S.m) : ℚ :=
  ∑ i, tpow S t i j + ((n : ℚ) - 1) * ∑ i : Fin S.m, (if i = S.p ∧ j = S.p then s else 0)

/-- The filter `g_(a,i)` on a main coordinate (it does not depend on `a`). -/
def gMain (t s ν : ℚ) (n : ℕ) (j : Fin S.m) : ℚ := invSqrtApprox (cMain S t s n j) ν

/-- The filter on the auxiliary coordinates, whose column sums are `2`. -/
def gAux (ν : ℚ) : ℚ := invSqrtApprox 2 ν

/-- The entry `R^a_ij` of the block `R^a`, with `x = X̄_aa`. -/
def rQ (t s α' : ℚ) (n κ : ℕ) (x : ℚ) (i j : Fin S.m) : ℚ :=
  if i = j then α' + (if i = S.p then 2 * s ^ 2 * x - ((n : ℚ) - 1) * s ^ 2 else 0)
  else (κ : ℚ) * pQ S t i j

/-- `f_(b,j) = ∑_x g_x⁻² D̂_x,(b,j)` on a main column, with `x = X̄_bb`. -/
def fMain (t s ν α' : ℚ) (n κ : ℕ) (x : ℚ) (j : Fin S.m) : ℚ :=
  ∑ i, (gMain S t s ν n i)⁻¹ ^ 2 * dQ S i j +
    ((n : ℚ) - 1) * ∑ i, (gMain S t s ν n i)⁻¹ ^ 2 * (if i = S.p ∧ j = S.p then s else 0) +
    ∑ i, (gAux ν)⁻¹ ^ 2 * rQ S t s α' n κ x i j

/-- `f` on an auxiliary column. -/
def fAux (ν : ℚ) : ℚ := (gAux ν)⁻¹ ^ 2

/-- The column sum of `Â` at a coordinate. -/
def cC (t s : ℚ) (n : ℕ) (y : Code S.m) : ℚ := if y.1 = true then 2 else cMain S t s n y.2.2

/-- The filter `g` at a coordinate. -/
def gC (t s ν : ℚ) (n : ℕ) (y : Code S.m) : ℚ :=
  if y.1 = true then gAux ν else gMain S t s ν n y.2.2

/-- `f` at a coordinate, with `x = X̄_bb` for its block `b`. -/
def fC (t s ν α' : ℚ) (n κ : ℕ) (x : ℚ) (y : Code S.m) : ℚ :=
  if y.1 = true then fAux ν else fMain S t s ν α' n κ x y.2.2

/-- The filter `g'` at a coordinate, with `x = X̄_bb` for its block `b`. -/
def gpC (t s ν α' : ℚ) (n κ : ℕ) (x : ℚ) (y : Code S.m) : ℚ :=
  invSqrtApprox (fC S t s ν α' n κ x y) ν

/-- The entry of `Â` at two coordinates. -/
def ahC (t s : ℚ) (x y : Code S.m) : ℚ :=
  if x.1 = false ∧ y.1 = false then
    (if x.2.1 = y.2.1 then tpow S t x.2.2 y.2.2 else if x.2.2 = S.p ∧ y.2.2 = S.p then s else 0)
  else if x.1 = true ∧ y.1 = false then 0 else if x.2 = y.2 then 1 else 0

/-- The entry of `L̂` at two coordinates. -/
def lhC (s : ℚ) (x y : Code S.m) : ℚ :=
  if x.1 = false ∧ y.1 = false then
    (if x.2.1 = y.2.1 then lQ S x.2.2 y.2.2 else if x.2.2 = S.p ∧ y.2.2 = S.p then s else 0)
  else if x.1 = true ∧ y.1 = true ∧ x.2 = y.2 then 1 else 0

/-- The entry of `D̂` at two coordinates, with `xa = X̄_aa` for the block `a` of the row. -/
def dhC (t s α' : ℚ) (n κ : ℕ) (xa : ℚ) (x y : Code S.m) : ℚ :=
  if x.1 = false ∧ y.1 = false then
    (if x.2.1 = y.2.1 then dQ S x.2.2 y.2.2 else if x.2.2 = S.p ∧ y.2.2 = S.p then s else 0)
  else if x.1 = true ∧ y.1 = false then
    (if x.2.1 = y.2.1 then rQ S t s α' n κ xa x.2.2 y.2.2 else 0)
  else if x.1 = true ∧ y.1 = true ∧ x.2 = y.2 then 1 else 0

/-- The entry of `Ê` at two coordinates, with `xab = X̄_ab` for the blocks of the row and the
column. -/
def ehC (s : ℚ) (xab : ℚ) (x y : Code S.m) : ℚ :=
  if x.1 = false ∧ y.1 = false then
    (if x.2.1 = y.2.1 then S.E x.2.2 y.2.2 else if x.2.2 = S.p ∧ y.2.2 = S.p then s * xab else 0)
  else if x.1 = true ∧ y.1 = true ∧ x.2 = y.2 then 1 else 0

/-- The entry of `A₁ = (1 - ε)(Â G² + Λ) + ε J / d`, `d = 2 m n`, `ε = ν`. -/
def a1C (t s ν : ℚ) (n : ℕ) (x y : Code S.m) : ℚ :=
  (1 - ν) * (ahC S t s x y * gC S t s ν n y ^ 2 +
    (if x = y then 1 - cC S t s n y * gC S t s ν n y ^ 2 else 0)) + ν / (2 * S.m * n)

/-- The entry of `B₁ = (1 - ε)(G L̂ G + Λ) + ε I / d`. -/
def b1C (t s ν : ℚ) (n : ℕ) (x y : Code S.m) : ℚ :=
  (1 - ν) * (gC S t s ν n x * lhC S s x y * gC S t s ν n y +
    (if x = y then 1 - cC S t s n y * gC S t s ν n y ^ 2 else 0)) +
    ν / (2 * S.m * n) * (if x = y then 1 else 0)

/-- The entry of `A₂ = (1 - ε)(G⁻² D̂ G'² + Λ') + ε J / d`, with `xa = X̄_aa`, `xb = X̄_bb`. -/
def a2C (t s ν α' : ℚ) (n κ : ℕ) (xa xb : ℚ) (x y : Code S.m) : ℚ :=
  (1 - ν) * ((gC S t s ν n x)⁻¹ ^ 2 * dhC S t s α' n κ xa x y * gpC S t s ν α' n κ xb y ^ 2 +
    (if x = y then 1 - fC S t s ν α' n κ xb y * gpC S t s ν α' n κ xb y ^ 2 else 0)) +
    ν / (2 * S.m * n)

/-- The entry of `B₂ = (1 - ε)(G⁻¹ G' Ê G' G⁻¹ + Λ') + ε I / d`, with `xa = X̄_aa`,
`xb = X̄_bb` and `xab = X̄_ab`. -/
def b2C (t s ν α' : ℚ) (n κ : ℕ) (xa xb xab : ℚ) (x y : Code S.m) : ℚ :=
  (1 - ν) * ((gC S t s ν n x)⁻¹ * gpC S t s ν α' n κ xa x * ehC S s xab x y *
      ((gC S t s ν n y)⁻¹ * gpC S t s ν α' n κ xb y) +
    (if x = y then 1 - fC S t s ν α' n κ xb y * gpC S t s ν α' n κ xb y ^ 2 else 0)) +
    ν / (2 * S.m * n) * (if x = y then 1 else 0)

/-! ## Polynomial time -/

variable {S} {α : Type} [Enc α] {t s ν α' xa xb xab : α → ℚ} {n κ : α → ℕ} {j : α → Fin S.m}
  {x y : α → Code S.m}

/-- Polynomial time of the map of Theorem C: the column sums `c_j`. -/
@[fun_prop]
theorem polyTime_cMain (ht : PolyTime t) (hs : PolyTime s) (hn : PolyTime n) (hj : PolyTime j) :
    PolyTime fun a => cMain S (t a) (s a) (n a) (j a) := by
  unfold cMain
  refine rat_add (polyTime_finSum fun i => by with_reducible_and_instances fun_prop)
    (rat_mul (by with_reducible_and_instances fun_prop)
      (polyTime_finSum fun i => by with_reducible_and_instances fun_prop))

/-- Polynomial time of the map of Theorem C: the filters `g`. -/
@[fun_prop]
theorem polyTime_gMain (ht : PolyTime t) (hs : PolyTime s) (hν : PolyTime ν) (hn : PolyTime n)
    (hj : PolyTime j) : PolyTime fun a => gMain S (t a) (s a) (ν a) (n a) (j a) := by
  unfold gMain; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: the filters `g`. -/
@[fun_prop]
theorem polyTime_gAux (hν : PolyTime ν) : PolyTime fun a => gAux (ν a) := by
  unfold gAux; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: the entries of `R`. -/
@[fun_prop]
theorem polyTime_rQ {i : α → Fin S.m} (ht : PolyTime t) (hs : PolyTime s) (hα : PolyTime α')
    (hn : PolyTime n) (hκ : PolyTime κ) (hx : PolyTime xa) (hi : PolyTime i) (hj : PolyTime j) :
    PolyTime fun a => rQ S (t a) (s a) (α' a) (n a) (κ a) (xa a) (i a) (j a) := by
  unfold rQ; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: the sums `f_j`. -/
@[fun_prop]
theorem polyTime_fMain (ht : PolyTime t) (hs : PolyTime s) (hν : PolyTime ν) (hα : PolyTime α')
    (hn : PolyTime n) (hκ : PolyTime κ) (hx : PolyTime xa) (hj : PolyTime j) :
    PolyTime fun a => fMain S (t a) (s a) (ν a) (α' a) (n a) (κ a) (xa a) (j a) := by
  unfold fMain
  refine rat_add (rat_add (polyTime_finSum fun i => by with_reducible_and_instances fun_prop)
    (rat_mul (by with_reducible_and_instances fun_prop)
      (polyTime_finSum fun i => by with_reducible_and_instances fun_prop)))
    (polyTime_finSum fun i => by with_reducible_and_instances fun_prop)

/-- Polynomial time of the map of Theorem C: the sums `f_j`. -/
@[fun_prop]
theorem polyTime_fAux (hν : PolyTime ν) : PolyTime fun a => fAux (ν a) := by
  unfold fAux; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: the column sums `c_j`. -/
@[fun_prop]
theorem polyTime_cC (ht : PolyTime t) (hs : PolyTime s) (hn : PolyTime n) (hy : PolyTime y) :
    PolyTime fun a => cC S (t a) (s a) (n a) (y a) := by
  unfold cC; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: the filters `g`. -/
@[fun_prop]
theorem polyTime_gC (ht : PolyTime t) (hs : PolyTime s) (hν : PolyTime ν) (hn : PolyTime n)
    (hy : PolyTime y) : PolyTime fun a => gC S (t a) (s a) (ν a) (n a) (y a) := by
  unfold gC; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: the sums `f_j`. -/
@[fun_prop]
theorem polyTime_fC (ht : PolyTime t) (hs : PolyTime s) (hν : PolyTime ν) (hα : PolyTime α')
    (hn : PolyTime n) (hκ : PolyTime κ) (hx : PolyTime xa) (hy : PolyTime y) :
    PolyTime fun a => fC S (t a) (s a) (ν a) (α' a) (n a) (κ a) (xa a) (y a) := by
  unfold fC; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: the filters `g'`. -/
@[fun_prop]
theorem polyTime_gpC (ht : PolyTime t) (hs : PolyTime s) (hν : PolyTime ν) (hα : PolyTime α')
    (hn : PolyTime n) (hκ : PolyTime κ) (hx : PolyTime xa) (hy : PolyTime y) :
    PolyTime fun a => gpC S (t a) (s a) (ν a) (α' a) (n a) (κ a) (xa a) (y a) := by
  unfold gpC; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: the entries of `Â`. -/
@[fun_prop]
theorem polyTime_ahC (ht : PolyTime t) (hs : PolyTime s) (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => ahC S (t a) (s a) (x a) (y a) := by
  unfold ahC; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: the entries of `L̂`. -/
@[fun_prop]
theorem polyTime_lhC (hs : PolyTime s) (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => lhC S (s a) (x a) (y a) := by
  unfold lhC; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: the entries of `D̂`. -/
@[fun_prop]
theorem polyTime_dhC (ht : PolyTime t) (hs : PolyTime s) (hα : PolyTime α') (hn : PolyTime n)
    (hκ : PolyTime κ) (hxa : PolyTime xa) (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => dhC S (t a) (s a) (α' a) (n a) (κ a) (xa a) (x a) (y a) := by
  unfold dhC; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: the entries of `Ê`. -/
@[fun_prop]
theorem polyTime_ehC (hs : PolyTime s) (hxab : PolyTime xab) (hx : PolyTime x)
    (hy : PolyTime y) : PolyTime fun a => ehC S (s a) (xab a) (x a) (y a) := by
  unfold ehC; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: the entries of `A₁`. -/
theorem polyTime_a1C (ht : PolyTime t) (hs : PolyTime s) (hν : PolyTime ν) (hn : PolyTime n)
    (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => a1C S (t a) (s a) (ν a) (n a) (x a) (y a) := by
  unfold a1C; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: the entries of `B₁`. -/
theorem polyTime_b1C (ht : PolyTime t) (hs : PolyTime s) (hν : PolyTime ν) (hn : PolyTime n)
    (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => b1C S (t a) (s a) (ν a) (n a) (x a) (y a) := by
  unfold b1C; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: the entries of `A₂`. -/
theorem polyTime_a2C (ht : PolyTime t) (hs : PolyTime s) (hν : PolyTime ν) (hα : PolyTime α')
    (hn : PolyTime n) (hκ : PolyTime κ) (hxa : PolyTime xa) (hxb : PolyTime xb) (hx : PolyTime x)
    (hy : PolyTime y) :
    PolyTime fun a => a2C S (t a) (s a) (ν a) (α' a) (n a) (κ a) (xa a) (xb a) (x a) (y a) := by
  unfold a2C; with_reducible_and_instances fun_prop

/-- Polynomial time of the map of Theorem C: the entries of `B₂`. -/
theorem polyTime_b2C (ht : PolyTime t) (hs : PolyTime s) (hν : PolyTime ν) (hα : PolyTime α')
    (hn : PolyTime n) (hκ : PolyTime κ) (hxa : PolyTime xa) (hxb : PolyTime xb)
    (hxab : PolyTime xab) (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a =>
      b2C S (t a) (s a) (ν a) (α' a) (n a) (κ a) (xa a) (xb a) (xab a) (x a) (y a) := by
  unfold b2C; with_reducible_and_instances fun_prop

end FactorWidthTwoPptChannelCompositions.Channel
