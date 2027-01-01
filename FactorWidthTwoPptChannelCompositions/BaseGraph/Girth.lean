/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.BaseGraph.Rounding
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.BigOperators

/-! # A sparse graph without a large cut and without short cycles

The random step of the construction of the base graph, by Erdős's deletion method. For every `g`
and every real `c` with `0 < c < 1` there are `N ≥ 1` and a nonempty finite family of pairs
`(s i, t i)` of distinct points of `Fin N`, no two of them equal, such that
`∑ i, x (s i) x (t i) > -c |I|` for all signs `x`, and every cycle of the graph with these edges is
longer than `g` (`exists_edges`).

Take `m = D N` pairs of points independently and uniformly at random, as a uniform average over
all functions `Fin m → Fin N × Fin N`. Set `δ = c / 4` and choose `D` with `δ² D > 6`.
For `N ≥ 1` and any fixed sign assignment, the probability that the sum is at most `-δ m` is
at most `exp (-δ² m / 2)`. Summing these probabilities over all sign assignments gives at most
`1/4`. The expected number of closed chains of lengths `1` through `g + 2` with distinct pair
indices is bounded independently of `N`. For sufficiently large `N`, some sample has fewer than
`δ m` such chains and every sign assignment gives a sum greater than `-δ m`. We remove the pairs
whose indices occur first in any such chain. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.BaseGraph

open Finset

/-- The graph with the edges `{s i, t i}`, without loops. -/
def edgeGraph {V I : Type*} (s t : I → V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ i, (s i = a ∧ t i = b) ∨ (s i = b ∧ t i = a)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ => Or.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {N m : ℕ}

/-- The pairs `ω (j 0), …, ω (j n)`, with different indices, join `v 0, …, v n` in a cycle, each in
one of its two directions. For `n = 0` it is a pair of equal points, for `n = 1` a repeated pair. -/
def Chain (ω : Fin m → Fin N × Fin N) (n : ℕ) (j : Fin (n + 1) → Fin m)
    (v : Fin (n + 1) → Fin N) : Prop :=
  Function.Injective j ∧
    ∀ k, ω (j k) = (v k, v (k + 1)) ∨ ω (j k) = (v (k + 1), v k)

open Classical in
/-- The number of choices for which a given chain is present. -/
lemma card_chain (n : ℕ) (j : Fin (n + 1) → Fin m) (v : Fin (n + 1) → Fin N) :
    #{ω : Fin m → Fin N × Fin N | Chain ω n j v} * (N * N) ^ (n + 1) ≤
      2 ^ (n + 1) * (N * N) ^ m := by
  by_cases hj : Function.Injective j
  swap
  · have : #{ω : Fin m → Fin N × Fin N | Chain ω n j v} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun ω _ h => hj h.1
    rw [this, zero_mul]
    exact Nat.zero_le _
  let A : Fin m → Finset (Fin N × Fin N) := fun i =>
    if h : ∃ k, j k = i then
      {(v h.choose, v (h.choose + 1)), (v (h.choose + 1), v h.choose)} else univ
  have hsub : ({ω : Fin m → Fin N × Fin N | Chain ω n j v} : Finset _) ⊆ Fintype.piFinset A := by
    intro ω hω
    rw [mem_filter] at hω
    rw [Fintype.mem_piFinset]
    intro i
    by_cases h : ∃ k, j k = i
    · simp only [A, h, dite_true, mem_insert, mem_singleton]
      have := hω.2.2 h.choose
      rwa [h.choose_spec] at this
    · simp only [A, h, dite_false, mem_univ]
  have hcard := (card_le_card hsub).trans_eq (Fintype.card_piFinset A)
  have him : #(univ.image j) = n + 1 := by
    rw [card_image_of_injective _ hj, card_univ, Fintype.card_fin]
  have hpow : ∀ q : ℕ, ∏ i : Fin m, (if i ∈ univ.image j then q else 1) = q ^ (n + 1) := by
    intro q
    rw [prod_ite_mem, univ_inter, prod_const, him]
  have hterm : ∀ i, #(A i) * (if i ∈ univ.image j then N * N else 1) ≤
      (if i ∈ univ.image j then 2 else 1) * (N * N) := by
    intro i
    by_cases h : ∃ k, j k = i
    · have hi : i ∈ univ.image j := by simpa using h
      simp only [A, h, hi, dite_true, ite_true]
      exact Nat.mul_le_mul_right _ (card_le_two)
    · have hi : i ∉ univ.image j := by simpa using h
      simp only [A, h, hi, dite_false, ite_false, card_univ, Fintype.card_prod, Fintype.card_fin]
      omega
  calc #{ω : Fin m → Fin N × Fin N | Chain ω n j v} * (N * N) ^ (n + 1)
      ≤ (∏ i, #(A i)) * ∏ i : Fin m, (if i ∈ univ.image j then N * N else 1) := by
        rw [hpow]; exact Nat.mul_le_mul_right _ hcard
    _ = ∏ i, #(A i) * (if i ∈ univ.image j then N * N else 1) := prod_mul_distrib.symm
    _ ≤ ∏ i : Fin m, (if i ∈ univ.image j then 2 else 1) * (N * N) :=
        prod_le_prod fun i _ => hterm i
    _ = 2 ^ (n + 1) * (N * N) ^ m := by
        rw [prod_mul_distrib, hpow, prod_const, card_univ, Fintype.card_fin]

open Classical in
/-- The closed chains of `n + 1` pairs. -/
noncomputable def chains (ω : Fin m → Fin N × Fin N) (n : ℕ) :
    Finset ((Fin (n + 1) → Fin m) × (Fin (n + 1) → Fin N)) :=
  {p | Chain ω n p.1 p.2}

/-- The average number of closed chains of `n + 1` pairs does not grow with `N`. -/
lemma sum_card_chains (hN : 0 < N) (D n : ℕ) (hm : m = D * N) :
    ∑ ω : Fin m → Fin N × Fin N, #(chains ω n) ≤ (2 * D) ^ (n + 1) * (N * N) ^ m := by
  classical
  have h1 : ∑ ω : Fin m → Fin N × Fin N, #(chains ω n) =
      ∑ p : (Fin (n + 1) → Fin m) × (Fin (n + 1) → Fin N),
        #{ω : Fin m → Fin N × Fin N | Chain ω n p.1 p.2} := by
    simp only [chains, card_filter]
    exact sum_comm
  have hpos : 0 < (N * N) ^ (n + 1) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  rw [h1, sum_mul]
  refine (sum_le_sum fun p _ => card_chain n p.1 p.2).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, hm]
  ring

/-- The exponential moment of one random pair. -/
lemma sum_exp_pair (x : Fin N → Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ p : Fin N × Fin N, Real.exp (-δ * (sgn (x p.1) * sgn (x p.2))) ≤
      (N * N : ℝ) * Real.exp (δ ^ 2 / 2) := by
  have h1 : ∀ p : Fin N × Fin N, Real.exp (-δ * (sgn (x p.1) * sgn (x p.2))) =
      Real.cosh δ - Real.sinh δ * (sgn (x p.1) * sgn (x p.2)) := by
    intro p
    have : sgn (x p.1) * sgn (x p.2) = 1 ∨ sgn (x p.1) * sgn (x p.2) = -1 := by
      cases x p.1 <;> cases x p.2 <;> simp [sgn]
    rcases this with h | h <;> rw [h]
    · rw [mul_one, mul_one, Real.cosh_sub_sinh]
    · rw [mul_neg_one, neg_neg, mul_neg_one, sub_neg_eq_add, Real.cosh_add_sinh]
  have h2 : ∑ p : Fin N × Fin N, sgn (x p.1) * sgn (x p.2) = (∑ a, sgn (x a)) ^ 2 := by
    rw [sq, sum_mul_sum, Fintype.sum_prod_type]
  simp only [h1, sum_sub_distrib, ← mul_sum, h2, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have h3 : 0 ≤ Real.sinh δ * (∑ a, sgn (x a)) ^ 2 :=
    mul_nonneg (Real.sinh_nonneg_iff.mpr hδ) (sq_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq δ)
    (show (0 : ℝ) ≤ N * N by positivity)
  linarith

open Classical in
/-- For fixed signs, few choices have a sum far below zero. -/
lemma card_low (x : Fin N → Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    (#{ω : Fin m → Fin N × Fin N |
      ∑ i, sgn (x (ω i).1) * sgn (x (ω i).2) ≤ -(δ * m)} : ℝ) ≤
      Real.exp (-(δ ^ 2 * m / 2)) * (N * N : ℝ) ^ m := by
  have h1 : (#{ω : Fin m → Fin N × Fin N |
      ∑ i, sgn (x (ω i).1) * sgn (x (ω i).2) ≤ -(δ * m)} : ℝ) ≤
      ∑ ω : Fin m → Fin N × Fin N, Real.exp (-(δ ^ 2 * m)) *
        ∏ i, Real.exp (-δ * (sgn (x (ω i).1) * sgn (x (ω i).2))) := by
    rw [card_filter]
    push_cast
    refine sum_le_sum fun ω _ => ?_
    rw [← Real.exp_sum, ← Real.exp_add, ← mul_sum]
    split_ifs with h
    · rw [← Real.exp_zero]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_le_mul_of_nonneg_left h hδ]
    · exact (Real.exp_pos _).le
  refine h1.trans ?_
  rw [← mul_sum, ← Fintype.sum_pow (fun p : Fin N × Fin N =>
    Real.exp (-δ * (sgn (x p.1) * sgn (x p.2)))) m]
  have h2 : (∑ p : Fin N × Fin N, Real.exp (-δ * (sgn (x p.1) * sgn (x p.2)))) ^ m ≤
      ((N * N : ℝ) * Real.exp (δ ^ 2 / 2)) ^ m :=
    pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le) (sum_exp_pair x hδ) m
  refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add, mul_comm]
  congr 2
  ring

open Classical in
/-- The number of pairs of a choice and signs with a sum far below zero. -/
lemma sum_card_low {D : ℕ} (hN : 0 < N) (hm : m = D * N) {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : 6 < δ ^ 2 * D) :
    ∑ x : Fin N → Bool, (#{ω : Fin m → Fin N × Fin N |
      ∑ i, sgn (x (ω i).1) * sgn (x (ω i).2) ≤ -(δ * m)} : ℝ) ≤ 1 / 4 * (N * N : ℝ) ^ m := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmN : (m : ℝ) = D * N := by rw [hm, Nat.cast_mul]
  have hW : (0 : ℝ) ≤ (N * N : ℝ) ^ m := by positivity
  have hexp : Real.exp (-(δ ^ 2 * m / 2)) ≤ Real.exp (-(3 * N)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [hmN]
    nlinarith
  refine (sum_le_sum fun x _ => (card_low x hδ).trans
    (mul_le_mul_of_nonneg_right hexp hW)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hW
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : (2 : ℝ) ^ N ≤ Real.exp N := by
    calc (2 : ℝ) ^ N ≤ Real.exp 1 ^ N := pow_le_pow_left₀ (by norm_num) he N
      _ = Real.exp N := by rw [← Real.exp_nat_mul, mul_one]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  rw [Nat.cast_pow, Nat.cast_ofNat]
  calc (2 : ℝ) ^ N * Real.exp (-(3 * N)) ≤ Real.exp N * Real.exp (-(3 * N)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Real.exp (-(2 * N)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
    _ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) h4

/-- The first-moment argument for two kinds of fault: if the bad pairs number at most a quarter of
the choices and `cnt` has average at most `C`, some choice has no bad pair and `cnt < 2 C + 1`. -/
lemma exists_good {Ω X : Type*} [Fintype Ω] [Fintype X] [Nonempty Ω] (bad : X → Ω → Prop)
    [∀ x, DecidablePred (bad x)] (cnt : Ω → ℕ) (C : ℕ)
    (hbad : ∑ x, (#{ω | bad x ω} : ℝ) ≤ 1 / 4 * Fintype.card Ω)
    (hcnt : ∑ ω, cnt ω ≤ C * Fintype.card Ω) :
    ∃ ω, (∀ x, ¬ bad x ω) ∧ (cnt ω : ℝ) < 2 * C + 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have hc0 : (0 : ℝ) < 2 * C + 1 := by positivity
  have hfail : ∀ ω, (1 : ℝ) ≤ ∑ x, (if bad x ω then (1 : ℝ) else 0) + (cnt ω : ℝ) / (2 * C + 1) := by
    intro ω
    have h0 : ∀ x ∈ (univ : Finset X), (0 : ℝ) ≤ (if bad x ω then (1 : ℝ) else 0) :=
      fun x _ => by split_ifs <;> norm_num
    by_cases h : ∃ x, bad x ω
    · obtain ⟨x, hx⟩ := h
      have h1 := single_le_sum h0 (mem_univ x)
      simp only [hx, ite_true] at h1
      have h2 : (0 : ℝ) ≤ (cnt ω : ℝ) / (2 * C + 1) := div_nonneg (Nat.cast_nonneg _) hc0.le
      linarith
    · have h2 : (1 : ℝ) ≤ (cnt ω : ℝ) / (2 * C + 1) := by
        rw [le_div_iff₀ hc0, one_mul]
        exact hcon ω fun x hx => h ⟨x, hx⟩
      linarith [sum_nonneg h0]
  have hsum := sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) => hfail ω
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one, sum_add_distrib, sum_comm, ← sum_div] at hsum
  have h1 : ∑ x, ∑ ω, (if bad x ω then (1 : ℝ) else 0) = ∑ x, (#{ω | bad x ω} : ℝ) :=
    sum_congr rfl fun x _ => by rw [card_filter]; push_cast; rfl
  rw [h1] at hsum
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h2 : (∑ ω, (cnt ω : ℝ)) / (2 * C + 1) ≤ 1 / 2 * Fintype.card Ω := by
    rw [div_le_iff₀ hc0]
    have : (∑ ω, (cnt ω : ℝ)) ≤ C * Fintype.card Ω := by exact_mod_cast hcnt
    nlinarith
  linarith

/-- A choice without bad signs and with few closed chains. -/
lemma exists_choice (g : ℕ) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ (N m : ℕ) (ω : Fin m → Fin N × Fin N), 0 < N ∧ 0 < m ∧
      (∀ x : Fin N → Bool, -(δ * m) < ∑ i, sgn (x (ω i).1) * sgn (x (ω i).2)) ∧
      ((∑ n ∈ range g, #(chains ω n) : ℕ) : ℝ) < δ * m := by
  classical
  obtain ⟨D, hD⟩ := exists_nat_gt (6 / δ ^ 2)
  have hD6 : 6 < δ ^ 2 * D := by
    rw [div_lt_iff₀ (by positivity)] at hD; linarith
  have hD0 : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; norm_num at hD6
    · exact h
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = ∑ n ∈ range g, (2 * D) ^ (n + 1) := ⟨_, rfl⟩
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * C + 1 : ℝ) / δ)
  have hNδ : (2 * C + 1 : ℝ) < δ * N := by
    rw [div_lt_iff₀ hδ0] at hN; linarith
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; norm_num at hNδ; linarith
    · exact h
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD0
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = D * N := ⟨_, rfl⟩
  have hT : (2 * C + 1 : ℝ) < δ * m := by
    have h1 : (N : ℝ) ≤ m := by
      rw [hm, Nat.cast_mul]
      exact le_mul_of_one_le_left (Nat.cast_nonneg N) hD1
    exact hNδ.trans_le (mul_le_mul_of_nonneg_left h1 hδ0.le)
  have hNe : Nonempty (Fin N) := ⟨⟨0, hN0⟩⟩
  have hcard : Fintype.card (Fin m → Fin N × Fin N) = (N * N) ^ m := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨ω, h1, h2⟩ := exists_good
    (fun (x : Fin N → Bool) (ω : Fin m → Fin N × Fin N) =>
      ∑ i, sgn (x (ω i).1) * sgn (x (ω i).2) ≤ -(δ * m))
    (fun ω => ∑ n ∈ range g, #(chains ω n)) C
    (by
      rw [hcard, Nat.cast_pow, Nat.cast_mul]
      exact sum_card_low hN0 hm hδ0.le hD6)
    (by
      rw [hcard, sum_comm, hC, sum_mul]
      exact sum_le_sum fun n _ => sum_card_chains hN0 D n hm)
  exact ⟨N, m, ω, hN0, hm ▸ Nat.mul_pos hD0 hN0, fun x => not_le.mp (h1 x), h2.trans hT⟩

/-- A graph of large girth in which no choice of signs gives a sum far below zero. -/
theorem exists_edges (g : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ (N : ℕ) (I : Type) (_ : Fintype I) (_ : Nonempty I) (s t : I → Fin N),
      0 < N ∧ (∀ i, s i ≠ t i) ∧ (∀ i j, s i = s j → t i = t j → i = j) ∧
      (∀ x : Fin N → Bool, -c * Fintype.card I < ∑ i, sgn (x (s i)) * sgn (x (t i))) ∧
      ∀ v (w : (edgeGraph s t).Walk v v), w.IsCycle → g < w.length := by
  classical
  obtain ⟨N, m, ω, hN, hm, hcut, hfew⟩ := exists_choice (g + 2) (δ := c / 4) (by positivity)
  set Q : Finset (Fin m) := (range (g + 2)).biUnion fun n => (chains ω n).image fun p => p.1 0
    with hQ
  have hQcard : (#Q : ℝ) < c / 4 * m := by
    refine lt_of_le_of_lt (Nat.cast_le.mpr ?_) hfew
    exact card_biUnion_le.trans (sum_le_sum fun n _ => card_image_le)
  have hnot : ∀ (n : ℕ), n < g + 2 → ∀ j v, Chain ω n j v → j 0 ∈ Q := by
    intro n hn j v h
    rw [hQ, mem_biUnion]
    exact ⟨n, mem_range.mpr hn, mem_image.mpr ⟨(j, v), by simp [chains, h], rfl⟩⟩
  have hcompl : (#Qᶜ : ℝ) = m - #Q := by
    have := card_add_card_compl Q
    rw [Fintype.card_fin] at this
    have h2 : (#Q : ℝ) + #Qᶜ = m := by exact_mod_cast this
    linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < #Qᶜ := by
    have : (0 : ℝ) < #Qᶜ := by rw [hcompl]; nlinarith
    exact_mod_cast this
  have hne : Nonempty ↥(Qᶜ) := (card_pos.mp hpos).to_subtype
  refine ⟨N, ↥(Qᶜ), inferInstance, hne, fun i => (ω i).1, fun i => (ω i).2, hN, ?_, ?_, ?_, ?_⟩
  · -- no loops
    intro i hi
    refine (mem_compl.mp i.2) (hnot 0 (by omega) (fun _ => i) (fun _ => (ω i).1) ⟨?_, ?_⟩)
    · intro a b _; exact Fin.ext (by omega)
    · intro k; exact Or.inl (Prod.ext rfl hi.symm)
  · -- no repeated pairs
    intro i j h1 h2
    by_contra hij
    have hij' : (i : Fin m) ≠ j := fun h => hij (Subtype.ext h)
    have hj : Function.Injective ![(i : Fin m), (j : Fin m)] :=
      Matrix.injective_pair_iff_ne.mpr hij'
    refine (mem_compl.mp i.2) (hnot 1 (by omega) ![(i : Fin m), (j : Fin m)]
      ![(ω i).1, (ω i).2] ⟨hj, ?_⟩)
    rw [Fin.forall_fin_two]
    exact ⟨Or.inl rfl, Or.inr (Prod.ext h1.symm h2.symm)⟩
  · -- the signs
    intro x
    have h1 := hcut x
    have h2 := sum_add_sum_compl Q fun i => sgn (x (ω i).1) * sgn (x (ω i).2)
    have h3 : ∑ i ∈ Q, sgn (x (ω i).1) * sgn (x (ω i).2) ≤ #Q := by
      rw [← mul_one (#Q : ℝ), ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun i _ => ?_
      cases x (ω i).1 <;> cases x (ω i).2 <;> norm_num [sgn]
    have h4 : ∑ i : ↥(Qᶜ), sgn (x (ω i).1) * sgn (x (ω i).2) =
        ∑ i ∈ Qᶜ, sgn (x (ω i).1) * sgn (x (ω i).2) :=
      sum_coe_sort Qᶜ fun i => sgn (x (ω i).1) * sgn (x (ω i).2)
    rw [h4, Fintype.card_coe, hcompl]
    have h5 : c * #Q ≤ c * (c / 4 * m) := mul_le_mul_of_nonneg_left hQcard.le hc0.le
    have h6 : c * (c / 4 * m) ≤ 1 * (c / 4 * m) :=
      mul_le_mul_of_nonneg_right hc1.le (by positivity)
    nlinarith
  · -- the girth
    intro v₀ w hw
    by_contra hlen
    push Not at hlen
    obtain ⟨n, hn⟩ : ∃ n, w.length = n + 1 :=
      ⟨w.length - 1, by have := hw.three_le_length; omega⟩
    have hstep : ∀ k : Fin (n + 1), ∃ i : ↥(Qᶜ),
        ((ω i).1 = w.getVert k ∧ (ω i).2 = w.getVert (k + 1)) ∨
          ((ω i).1 = w.getVert (k + 1) ∧ (ω i).2 = w.getVert k) :=
      fun k => (w.adj_getVert_succ (by omega)).2
    choose j hj using hstep
    have hsucc : ∀ k : Fin (n + 1), w.getVert ((k + 1 : Fin (n + 1)) : ℕ) = w.getVert (k + 1) := by
      intro k
      rw [Fin.val_add_one]
      split_ifs with h
      · subst h
        rw [Fin.val_last, ← hn, w.getVert_length, w.getVert_zero]
      · rfl
    refine (mem_compl.mp (j 0).2) (hnot n (by omega) (fun k => j k)
      (fun k => w.getVert k) ⟨?_, ?_⟩)
    · intro a b hab
      have hab' : (ω (j a)) = ω (j b) := congrArg ω hab
      have hs : ∀ k : Fin (n + 1), s((ω (j k)).1, (ω (j k)).2) =
          w.edges[(k : ℕ)]'(by rw [w.length_edges]; omega) := by
        intro k
        rw [SimpleGraph.Walk.getElem_edges]
        rcases hj k with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
      have h1 := hs a
      rw [hab', hs b] at h1
      exact Fin.ext ((List.Nodup.getElem_inj_iff hw.edges_nodup).mp h1.symm)
    · intro k
      simp only [hsucc]
      rcases hj k with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)

end FactorWidthTwoPptChannelCompositions.BaseGraph
