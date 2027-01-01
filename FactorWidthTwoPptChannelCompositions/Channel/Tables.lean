/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Simulate
public import FactorWidthTwoPptChannelCompositions.Arith
public import FactorWidthTwoPptChannelCompositions.Seed.Data
public import Mathlib.Algebra.BigOperators.Fin

/-! # Seed tables and fixed finite sums in polynomial time

The polynomial-time part of the map of Theorem C in the written proof uses the seed as fixed data.
This file proves that powers with a fixed exponent, sums over the fixed index set `Fin m`, the
seed indices `u % m`, and the seed tables (the powers `t ^ a_ij`, the entries of `E`, `|E|` and
`L = (1 - δ) J + δ I`, and the entries of `P(t) = A(t) |E|`) are computed in polynomial time. -/
@[expose] public section
noncomputable section
namespace FactorWidthTwoPptChannelCompositions.Channel

open PolyTime

variable {α : Type} [Enc α]

/-- Powers with a fixed exponent; needed for the entries of the triples. -/
@[fun_prop]
theorem polyTime_ratPow {x : α → ℚ} (hx : PolyTime x) (n : ℕ) :
    PolyTime fun a => x a ^ n := by
  induction n with
  | zero => simpa using const' (1 : ℚ)
  | succ n ih => exact (rat_mul ih hx).congr fun a => pow_succ _ _

/-- Integer powers with a fixed exponent; needed for `t ^ a_ij`. -/
theorem polyTime_ratZpow {x : α → ℚ} (hx : PolyTime x) (z : ℤ) :
    PolyTime fun a => x a ^ z := by
  rcases z with n | n
  · exact (polyTime_ratPow hx n).congr fun a => zpow_natCast _ _
  · exact ((polyTime_ratPow hx (n + 1)).rat_inv).congr fun a => zpow_negSucc _ _

/-- Sums over the fixed index set `Fin m`; needed for the column sums and `f_j`. -/
theorem polyTime_finSum {m : ℕ} {h : α → Fin m → ℚ} (hh : ∀ i, PolyTime fun a => h a i) :
    PolyTime fun a => ∑ i, h a i := by
  induction m with
  | zero => simpa using const' (0 : ℚ)
  | succ m ih =>
    exact (rat_add (hh 0) (ih (h := fun a i => h a i.succ) fun i => hh i.succ)).congr
      fun a => Fin.sum_univ_succ _

/-- A function of two seed indices, a fixed finite table; needed for the seed tables. -/
theorem polyTime_table2 {m : ℕ} {β : Type} [Enc β] (f : Fin m → Fin m → β) {i j : α → Fin m}
    (hi : PolyTime i) (hj : PolyTime j) : PolyTime fun a => f (i a) (j a) :=
  (ofFinite (fun p : Fin m × Fin m => f p.1 p.2)).comp' (hi.pair hj)

variable (S : Seed)

/-- The seed index `u % m`. -/
def finOf (u : ℕ) : Fin S.m := ⟨u % S.m, Nat.mod_lt _ (by have := S.three_le; omega)⟩

/-- Polynomial time of the map of Theorem C: the seed index `u % m`. -/
@[fun_prop]
theorem polyTime_finOf {u : α → ℕ} (hu : PolyTime u) : PolyTime fun a => Channel.finOf S (u a) :=
  (mod hu (const' S.m)).of_enc_eq fun _ => rfl

/-- `t ^ a_ij`. -/
def tpow (t : ℚ) (i j : Fin S.m) : ℚ := t ^ S.a i j

/-- `|E_ij|`, the entry of `D`. -/
def dQ (i j : Fin S.m) : ℚ := |S.E i j|

/-- The entry `1` (for `i = j`) or `1 - δ` of `L`. -/
def lQ (i j : Fin S.m) : ℚ := if i = j then 1 else 1 - S.δ

/-- The entry `P_ij(t) = ∑_z t ^ a_iz |E_zj|` of `P(t) = A(t) D`. -/
def pQ (t : ℚ) (i j : Fin S.m) : ℚ := ∑ z, tpow S t i z * dQ S z j

variable {S}

/-- Polynomial time of the map of Theorem C: the powers `t ^ a_ij`. -/
@[fun_prop]
theorem polyTime_tpow {t : α → ℚ} {i j : α → Fin S.m} (ht : PolyTime t) (hi : PolyTime i)
    (hj : PolyTime j) : PolyTime fun a => Channel.tpow S (t a) (i a) (j a) := by
  have h : PolyTime fun p : ℚ × (Fin S.m × Fin S.m) => p.1 ^ S.a p.2.1 p.2.2 :=
    finiteCases (g := fun (x : ℚ) (q : Fin S.m × Fin S.m) => x ^ S.a q.1 q.2)
      fun q => polyTime_ratZpow id' _
  exact (h.comp' (ht.pair (hi.pair hj)) :).congr fun a => rfl

/-- Polynomial time of the map of Theorem C: the entries of `E`. -/
@[fun_prop]
theorem polyTime_seedE {i j : α → Fin S.m} (hi : PolyTime i) (hj : PolyTime j) :
    PolyTime fun a => S.E (i a) (j a) := polyTime_table2 S.E hi hj

/-- Polynomial time of the map of Theorem C: the entries of `D = |E|`. -/
@[fun_prop]
theorem polyTime_dQ {i j : α → Fin S.m} (hi : PolyTime i) (hj : PolyTime j) :
    PolyTime fun a => Channel.dQ S (i a) (j a) := polyTime_table2 (Channel.dQ S) hi hj

/-- Polynomial time of the map of Theorem C: the entries of `L`. -/
@[fun_prop]
theorem polyTime_lQ {i j : α → Fin S.m} (hi : PolyTime i) (hj : PolyTime j) :
    PolyTime fun a => Channel.lQ S (i a) (j a) := polyTime_table2 (Channel.lQ S) hi hj

/-- Polynomial time of the map of Theorem C: the entries of `P(t)`. -/
@[fun_prop]
theorem polyTime_pQ {t : α → ℚ} {i j : α → Fin S.m} (ht : PolyTime t) (hi : PolyTime i)
    (hj : PolyTime j) : PolyTime fun a => Channel.pQ S (t a) (i a) (j a) := by
  unfold Channel.pQ
  exact polyTime_finSum (h := fun a z => Channel.tpow S (t a) (i a) z * Channel.dQ S z (j a))
    fun z => by with_reducible_and_instances fun_prop

end FactorWidthTwoPptChannelCompositions.Channel
