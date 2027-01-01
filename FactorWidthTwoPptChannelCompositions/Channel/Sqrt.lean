/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Arith
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Positivity

/-! # Integer square roots and the diagonal filters in polynomial time

Step 5 of the map of Theorem C in the written proof. The integer square root `Nat.sqrt` is
computed by bisection in `Nat.size n` steps, so it takes polynomial time. For a positive rational
`c` and `0 < ν ≤ 1`, `invSqrtApprox c ν = ⌊(Z² / c)^{1/2}⌋ / Z` with an integer `Z ≥ 2 (c + 1)/ν`
is a positive rational `g` with `1 - ν ≤ c g² ≤ 1`, also computed in polynomial time. -/
@[expose] public section
noncomputable section
namespace FactorWidthTwoPptChannelCompositions.Channel

/-- One bisection step for the integer square root of `n`: with `mid = ⌊(lo + hi)/2⌋`, the pair
`(lo, hi)` becomes `(mid, hi)` when `mid² ≤ n` and `(lo, mid)` otherwise. -/
def sqrtStep (n : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if (s.1 + s.2) / 2 * ((s.1 + s.2) / 2) ≤ n then ((s.1 + s.2) / 2, s.2)
  else (s.1, (s.1 + s.2) / 2)

/-- One bisection step keeps `lo² ≤ n < hi²` and halves `hi - lo - 1`; needed for
`iterate_sqrtStep`. -/
theorem sqrtStep_spec (n : ℕ) (s : ℕ × ℕ) (h1 : s.1 * s.1 ≤ n) (h2 : n < s.2 * s.2)
    (h3 : s.1 < s.2) :
    (sqrtStep n s).1 * (sqrtStep n s).1 ≤ n ∧ n < (sqrtStep n s).2 * (sqrtStep n s).2 ∧
      (sqrtStep n s).1 < (sqrtStep n s).2 ∧
      (sqrtStep n s).2 - (sqrtStep n s).1 - 1 ≤ (s.2 - s.1 - 1) / 2 := by
  unfold sqrtStep
  split_ifs with h
  · dsimp only
    refine ⟨h, h2, by omega, by omega⟩
  · dsimp only
    have : s.1 < (s.1 + s.2) / 2 := by
      by_contra h'
      exact h (le_trans (Nat.mul_self_le_mul_self (by omega)) h1)
    exact ⟨h1, not_le.mp h, this, by omega⟩

/-- The iterates of the bisection step, started at `(0, n + 1)`; needed for `sqrt_eq_iterate`. -/
theorem iterate_sqrtStep (n k : ℕ) :
    let s := (sqrtStep n)^[k] (0, n + 1)
    s.1 * s.1 ≤ n ∧ n < s.2 * s.2 ∧ s.1 < s.2 ∧ s.2 - s.1 - 1 ≤ n / 2 ^ k := by
  induction k with
  | zero => simp only [Function.iterate_zero, id, pow_zero, Nat.div_one]; refine ⟨by simp,
      by nlinarith, by omega, by omega⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨g1, g2, g3, g4⟩ := sqrtStep_spec n _ h1 h2 h3
    refine ⟨g1, g2, g3, g4.trans ?_⟩
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right h4

/-- Bisection computes the integer square root in `Nat.size n` steps. -/
theorem sqrt_eq_iterate (n : ℕ) : ((sqrtStep n)^[Nat.size n] (0, n + 1)).1 = Nat.sqrt n := by
  obtain ⟨h1, h2, h3, h4⟩ := iterate_sqrtStep n (Nat.size n)
  have h0 : n / 2 ^ Nat.size n = 0 := Nat.div_eq_of_lt (Nat.lt_size_self n)
  rw [h0] at h4
  refine Nat.eq_sqrt.2 ⟨h1, ?_⟩
  have : ((sqrtStep n)^[Nat.size n] (0, n + 1)).2 = ((sqrtStep n)^[Nat.size n] (0, n + 1)).1 + 1 :=
    by omega
  rwa [this] at h2

/-- The integer square root takes polynomial time. -/
theorem polyTime_sqrt : PolyTime fun n : ℕ => Nat.sqrt n := by
  have h : PolyTime fun n : ℕ => (sqrtStep n)^[(Unary.mk (Nat.size n)).val] (0, n + 1) := by
    refine PolyTime.iterate_inv (by unfold sqrtStep; with_reducible_and_instances fun_prop)
      (by with_reducible_and_instances fun_prop) (by with_reducible_and_instances fun_prop)
      (fun n s => s.1 ≤ n + 1 ∧ s.2 ≤ n + 1) (fun n => ⟨by omega, le_rfl⟩) (2 * .X + 15) ?_
    intro n s hs
    have hm : (s.1 + s.2) / 2 ≤ n + 1 := by omega
    have key : size (sqrtStep n s) ≤ 15 + 2 * size n := by
      have e1 := size_nat_mono hm
      have e2 := size_nat_mono hs.2
      have e3 := size_nat_mono hs.1
      have e4 := size_add_le n 1
      have e5 : size (1 : ℕ) = 7 := by rw [size_nat]; rfl
      unfold sqrtStep
      split_ifs <;> simp only [size_pair] <;> omega
    refine ⟨?_, ?_⟩
    · unfold sqrtStep; split_ifs <;> exact ⟨by omega, by omega⟩
    · have := size_pos s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      omega
  exact (h.fst).congr fun n => (sqrt_eq_iterate n).symm

/-- Composition form of `polyTime_sqrt`. -/
@[fun_prop]
theorem polyTime_natSqrt {α : Type*} [Enc α] {f : α → ℕ} (hf : PolyTime f) :
    PolyTime fun a => Nat.sqrt (f a) := polyTime_sqrt.comp' hf

/-- The natural number `Z`: the numerator of `2 (c + 1) / ν`, an integer `≥ 2 (c + 1) / ν`
when this is positive. -/
def zOf (c ν : ℚ) : ℕ := (2 * (c + 1) / ν).num.toNat

/-- The quotient of the numerator of `w` by its denominator (the floor of `w` when `w ≥ 0`). -/
def ratFloor (w : ℚ) : ℕ := w.num.toNat / w.den

/-- The rational `⌊(Z² / c)^{1/2}⌋ / Z` with `Z = zOf c ν`, the floor of `Z² / c` taken by
`ratFloor`. -/
def invSqrtApprox (c ν : ℚ) : ℚ :=
  (Nat.sqrt (ratFloor (((zOf c ν * zOf c ν : ℕ) : ℚ) / c)) : ℚ) / (zOf c ν : ℚ)

/-- Step 5 of the map of Theorem C: `invSqrtApprox` takes polynomial time. -/
@[fun_prop]
theorem polyTime_invSqrtApprox {α : Type*} [Enc α] {c ν : α → ℚ} (hc : PolyTime c)
    (hν : PolyTime ν) : PolyTime fun a => Channel.invSqrtApprox (c a) (ν a) := by
  unfold Channel.invSqrtApprox zOf ratFloor; with_reducible_and_instances fun_prop

/-- A positive rational is at most the natural number given by its numerator; used for `Z`. -/
theorem le_num_toNat {x : ℚ} (hx : 0 < x) : x ≤ (x.num.toNat : ℚ) ∧ 1 ≤ x.num.toNat := by
  have hn : 0 < x.num := Rat.num_pos.2 hx
  have e : ((x.num.toNat : ℕ) : ℚ) = (x.num : ℚ) := by
    rw [show ((x.num.toNat : ℕ) : ℚ) = ((x.num.toNat : ℤ) : ℚ) by norm_cast, Int.toNat_of_nonneg
      hn.le]
  refine ⟨?_, by omega⟩
  rw [e]
  conv_lhs => rw [← Rat.num_div_den x]
  have hd : (1 : ℚ) ≤ x.den := by exact_mod_cast x.den_pos
  exact div_le_self (by exact_mod_cast hn.le) hd

/-- The quotient of the numerator by the denominator of a nonnegative rational is its floor;
used for `⌊Z² / c⌋`. -/
theorem floor_spec {w : ℚ} (hw : 0 ≤ w) :
    ((w.num.toNat / w.den : ℕ) : ℚ) ≤ w ∧ w < ((w.num.toNat / w.den : ℕ) : ℚ) + 1 := by
  have hn : 0 ≤ w.num := Rat.num_nonneg.2 hw
  have e : ((w.num.toNat : ℕ) : ℚ) = (w.num : ℚ) := by
    rw [show ((w.num.toNat : ℕ) : ℚ) = ((w.num.toNat : ℤ) : ℚ) by norm_cast, Int.toNat_of_nonneg hn]
  have hw' : w = (w.num.toNat : ℚ) / w.den := by rw [e, Rat.num_div_den]
  have hd : (0 : ℚ) < w.den := by exact_mod_cast w.den_pos
  set n := w.num.toNat
  set d := w.den
  have h1 : n / d * d ≤ n := Nat.div_mul_le_self n d
  have h2 : n < (n / d + 1) * d := by
    have := Nat.div_add_mod n d
    have := Nat.mod_lt n w.den_pos
    nlinarith
  rw [hw']
  constructor
  · rw [le_div_iff₀ hd]; exact_mod_cast h1
  · rw [div_lt_iff₀ hd]; exact_mod_cast h2

/-- Step 5 of the map of Theorem C: the filter entry `g = invSqrtApprox c ν`. -/
theorem invSqrtApprox_spec {c ν : ℚ} (hc : 0 < c) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    0 < invSqrtApprox c ν ∧ 1 - ν ≤ c * invSqrtApprox c ν ^ 2 ∧
      c * invSqrtApprox c ν ^ 2 ≤ 1 := by
  set Zn := zOf c ν with hZn
  have hq0 : 0 < 2 * (c + 1) / ν := by positivity
  obtain ⟨hZ, hZ1⟩ := le_num_toNat hq0
  rw [show (2 * (c + 1) / ν).num.toNat = Zn from rfl] at hZ hZ1
  set Z : ℚ := (Zn : ℚ) with hZdef
  have hZ1' : (1 : ℚ) ≤ Z := by rw [hZdef]; exact_mod_cast hZ1
  have hZν : 2 * (c + 1) ≤ ν * Z := by
    rw [div_le_iff₀ hν] at hZ; linarith
  set w : ℚ := (((Zn * Zn : ℕ)) : ℚ) / c with hw
  have hw' : w = Z * Z / c := by rw [hw]; push_cast; rfl
  have hw0 : 0 ≤ w := by rw [hw']; positivity
  set q := ratFloor w with hq
  obtain ⟨f1, f2⟩ : (q : ℚ) ≤ w ∧ w < q + 1 := floor_spec hw0
  set r := Nat.sqrt q with hr
  have r1 : r * r ≤ q := Nat.sqrt_le q
  have r2 : q < (r + 1) * (r + 1) := Nat.lt_succ_sqrt q
  have hg : invSqrtApprox c ν = (r : ℚ) / Z := rfl
  rw [hg]
  have r1' : ((r : ℚ)) * r ≤ q := by exact_mod_cast r1
  have r2' : (q : ℚ) + 1 ≤ ((r : ℚ) + 1) * (r + 1) := by exact_mod_cast r2
  have hZ0 : 0 < Z := by linarith
  -- `c r² ≤ Z²` and `c (r + 1)² > Z²`
  have u1 : c * (r * r) ≤ Z * Z := by
    have : (r : ℚ) * r ≤ Z * Z / c := by linarith
    rwa [le_div_iff₀ hc, mul_comm] at this
  have u2 : Z * Z < c * ((r + 1) * (r + 1)) := by
    have : Z * Z / c < ((r : ℚ) + 1) * (r + 1) := by linarith
    rwa [div_lt_iff₀ hc, mul_comm _ c] at this
  have hr0 : (0 : ℚ) ≤ r := by positivity
  have hcr : c * r ≤ (c + 1) * Z / 2 := by
    by_contra h
    replace h := not_le.mp h
    have h' : 0 ≤ (c + 1) * Z / 2 := by positivity
    have : ((c + 1) * Z / 2) * ((c + 1) * Z / 2) < (c * r) * (c * r) := mul_self_lt_mul_self h' h
    nlinarith [sq_nonneg (c - 1)]
  refine ⟨?_, ?_, ?_⟩
  · have hZc : c < Z * Z := by nlinarith
    have hw1 : 1 ≤ w := by rw [hw', le_div_iff₀ hc]; linarith
    have hq1 : 1 ≤ q := by
      have : (0 : ℚ) < q := by linarith
      exact_mod_cast this
    have : 1 ≤ r := by
      by_contra h
      have : r = 0 := by omega
      rw [this] at r1 r2; omega
    have : (1 : ℚ) ≤ r := by exact_mod_cast this
    positivity
  · rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

end FactorWidthTwoPptChannelCompositions.Channel
