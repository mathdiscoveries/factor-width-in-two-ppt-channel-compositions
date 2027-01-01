/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Log

/-! # The numerical bounds in Sections 2.3 and 2.9

These calculations concern the prime, number of vertices and lift size in the written proof.
`Seed.BaseGraph` constructs a weighted base graph without choosing a prime. -/

@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.BaseGraph

/-- The explicit upper bound for the least prime in Section 2.3. -/
def q₀ : ℕ := 17 * 19657 * 2 ^ 791 + 1

private def squares (a q : ℕ) : ℕ → ℕ
  | 0 => a % q
  | n + 1 => squares a q n ^ 2 % q

private theorem squares_eq (a q n : ℕ) : squares a q n = a ^ (2 ^ n) % q := by
  induction n with
  | zero => simp [squares]
  | succ n ih =>
    rw [squares, ih, pow_succ 2 n, pow_mul, Nat.pow_mod (a ^ (2 ^ n)) 2 q]

private theorem residue_of_squares (a q n : ℕ)
    (h : (squares a q n + 1 % q) % q = 0) : q ∣ a ^ (2 ^ n) + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← squares_eq]
  exact h

/- Check the base-three congruence by 790 modular squarings. -/
set_option maxRecDepth 10000 in
private theorem residue : q₀ ∣ (3 ^ (17 * 19657)) ^ (2 ^ 790) + 1 :=
  residue_of_squares _ _ _ (by decide +kernel)

private theorem factor_large {r a q n : ℕ} (hr : r.Prime) (hd : r ∣ q)
    (hodd : ¬ 2 ∣ q) (hres : q ∣ a ^ (2 ^ n) + 1) : 2 ^ (n+1) < r := by
  have : Fact r.Prime := ⟨hr⟩
  let x := (a : ZMod r)
  have hx : x ^ (2 ^ n) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ r).mpr (hd.trans hres)
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow] at h
    exact eq_neg_of_add_eq_zero_left h
  have hn : x ^ (2 ^ n) ≠ 1 := by
    rw [hx, Ne, ZMod.neg_one_eq_one_iff]
    rintro (h|h)
    · exact hr.ne_one h
    · subst r
      exact hodd hd
  have hf : x ^ (2 ^ (n + 1)) = 1 := by rw [pow_succ, pow_mul, hx, neg_sq, one_pow]
  have hne : x ≠ 0 := by
    intro he
    rw [he, zero_pow (by positivity : (2:ℕ) ^ (n + 1) ≠ 0)] at hf
    exact zero_ne_one hf
  have h := ZMod.orderOf_dvd_card_sub_one hne
  rw [orderOf_eq_prime_pow hn hf] at h
  exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) h)
    (Nat.sub_lt hr.pos Nat.one_pos)

private theorem proth {a q n : ℕ} (h1 : 1 < q) (hodd : ¬ 2 ∣ q)
    (hsmall : q < (2 ^ (n+1)) ^ 2) (hres : q ∣ a ^ (2 ^ n) + 1) : q.Prime := by
  by_contra h
  have hl := factor_large (Nat.minFac_prime h1.ne') (Nat.minFac_dvd q) hodd hres
  exact hsmall.not_ge
    ((Nat.pow_le_pow_left hl.le 2).trans (Nat.minFac_sq_le_self (by omega) h))

/-- Proth certificate for the prime bounding the search in Section 2.3. -/
theorem q₀_prime : q₀.Prime :=
  proth (n := 790) (by decide +kernel) (by decide +kernel) (by decide +kernel) residue

theorem q₀_mod : q₀ % 68 = 1 := by decide +kernel

theorem q₀_not_le : ¬ q₀ ≤ 17 ^ 198 := by decide +kernel

private def vertices (q : ℕ) : ℕ := q * (q ^ 2 - 1) / 2

private theorem vertices_mono : Monotone vertices := fun _ _ hab =>
  Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right (Nat.pow_le_pow_left hab 2) 1))

/-- Size bounds for the formula of Section 2.9 at the least admissible prime.
The comparison is purely arithmetic and independent of the lift used for encoding. -/
theorem paper_size : ∃ q : ℕ, (q.Prime ∧ 17 ^ 198 < q ∧ q % 68 = 1) ∧
    (∀ r : ℕ, (r.Prime ∧ 17 ^ 198 < r ∧ r % 68 = 1) → q ≤ r) ∧ q ≤ q₀ ∧
    (let n := q * (q ^ 2 - 1) / 2
     let h := Nat.clog 2 n
     let m := n * (1 + 9 * (3 * h + 2))
     385 * 10 ^ 728 < n ∧ n < 413 * 10 ^ 728 ∧ (h = 2427 ∨ h = 2428) ∧
       252 * 10 ^ 733 < m ∧ m < 271 * 10 ^ 733) := by
  let P := fun q : ℕ => q.Prime ∧ 17 ^ 198 < q ∧ q % 68 = 1
  have h0 : P q₀ := ⟨q₀_prime, lt_of_not_ge q₀_not_le, q₀_mod⟩
  have hex : ∃ q, P q := ⟨q₀, h0⟩
  classical
  let q := Nat.find hex
  have hq : P q := Nat.find_spec hex
  have hle : q ≤ q₀ := Nat.find_min' hex h0
  have hlo : 385 * 10 ^ 728 < vertices q :=
    lt_of_lt_of_le (by decide +kernel : 385 * 10 ^ 728 < vertices (17 ^ 198))
      (vertices_mono hq.2.1.le)
  have hhi : vertices q < 413 * 10 ^ 728 :=
    lt_of_le_of_lt (vertices_mono hle) (by decide +kernel)
  have h1 : 2426 < Nat.clog 2 (vertices q) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (lt_trans (by decide +kernel) hlo)
  have h2 : Nat.clog 2 (vertices q) ≤ 2428 :=
    Nat.clog_le_of_le_pow (le_trans hhi.le (by decide +kernel))
  have hc : Nat.clog 2 (vertices q) = 2427 ∨ Nat.clog 2 (vertices q) = 2428 := by omega
  refine ⟨q, hq, fun _ hr => Nat.find_min' hex hr, hle, hlo, hhi, hc, ?_, ?_⟩
  · apply lt_of_lt_of_le _ (Nat.mul_le_mul hlo.le (show 65548 ≤
        1 + 9 * (3 * Nat.clog 2 (vertices q) + 2) by omega))
    decide +kernel
  · apply lt_of_le_of_lt (Nat.mul_le_mul hhi.le (show
        1 + 9 * (3 * Nat.clog 2 (vertices q) + 2) ≤ 65575 by omega))
    decide +kernel

/-- The optional explicit prime gives height 2428 and a lift size between
2.702 and 2.703 times 10^735 in the formula of Section 2.9. -/
theorem explicit_size :
    let n := q₀ * (q₀ ^ 2 - 1) / 2
    let h := Nat.clog 2 n
    let m := n * (1 + 9 * (3 * h + 2))
    h = 2428 ∧ 2702 * 10 ^ 732 < m ∧ m < 2703 * 10 ^ 732 := by
  have hl : 2427 < Nat.clog 2 (vertices q₀) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by decide +kernel)
  have hu : Nat.clog 2 (vertices q₀) ≤ 2428 := Nat.clog_le_of_le_pow (by decide +kernel)
  have he := le_antisymm hu hl
  refine ⟨he, ?_⟩
  unfold vertices at he
  rw [he]
  decide +kernel

end FactorWidthTwoPptChannelCompositions.BaseGraph
