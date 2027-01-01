/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.PrimesCongruentOne
public import Mathlib.Tactic.NormNum.Prime

/-! # Facts for the Ramanujan graphs of Lubotzky, Phillips and Sarnak

Steps of Section 2.3 and Section 6 ([LPS]) of the written proof, which takes its base graph from
their theorem. The Lean proof of the main theorems builds another base graph
(`Seed/BaseGraph.lean`) and does not use this file.

* `LPSRamanujan`: a restricted consequence of their theorem, as a proposition. The library neither
  proves nor assumes it.
* `exists_lps_prime`: there is a prime `q > 17^800` with `q ≡ 1 (mod 4)`, `17² < q` and `17` a
  square modulo `q` (Dirichlet's theorem for the progression `1 mod 68` and quadratic
  reciprocity). The written proof takes the least prime `q > 17^198` congruent to `1` modulo `68`.
* `girth_of_logb`: a cycle of length at least `2 log₁₇ q` with `q > 17^800` is longer than `1452`,
  which exceeds the `396` of the written proof.
* `posDef_one_add_smul_adj`: property (B1), `I + S/9` is positive definite when every eigenvalue
  of the symmetric matrix `S` is `18` or has modulus at most `2 √17`.
* `lpsRamanujan_pos`, `lpsRamanujan_neg`: two tests of `LPSRamanujan` for `p = 5` and `q = 29`.
-/

@[expose] public section

namespace FactorWidthTwoPptChannelCompositions

open Matrix

open Classical in
/-- A restricted consequence of A. Lubotzky, R. Phillips and P. Sarnak, *Ramanujan graphs*
(Combinatorica 8, 1988). For primes `p`, `q`
congruent to `1` modulo `4` with `p² < q` and `p` a square modulo `q`, there is a simple
`(p + 1)`-regular graph on `q(q² - 1)/2` vertices such that every eigenvalue of its adjacency matrix
other than `p + 1` has modulus at most `2 √p`, and every cycle has length at least `2 log_p q`.
The restrictions exclude `2 √p < q ≤ p²` and the bipartite case where `p` is a nonsquare modulo `q`.
Their graph `X^{p,q}` has these properties. The proposition does not require the graph to be
`X^{p,q}` or even to be connected. The eigenvalue bound exempts every eigenvector with eigenvalue
`p + 1`, so it imposes no requirement that this eigenvalue be simple.
The written proof takes its base graph from it. No compared theorem assumes it, and the package does
not prove it: the Lean proof of `encoding` builds another base graph (`exists_baseGraph`). -/
def LPSRamanujan : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ^ 2 < q → p % 4 = 1 → q % 4 = 1 → IsSquare (p : ZMod q) →
    ∃ G : SimpleGraph (Fin (q * (q ^ 2 - 1) / 2)),
      (∀ v, (G.neighborSet v).ncard = p + 1) ∧
      (∀ (μ : ℝ) (x : Fin (q * (q ^ 2 - 1) / 2) → ℝ), x ≠ 0 → G.adjMatrix ℝ *ᵥ x = μ • x →
        μ = p + 1 ∨ |μ| ≤ 2 * Real.sqrt p) ∧
      ∀ (a : Fin (q * (q ^ 2 - 1) / 2)) (c : G.Walk a a), c.IsCycle → 2 * Real.logb p q ≤ c.length

namespace BaseGraph

/-- The choice of the prime `q` in Section 2.3 and Section 6 ([LPS]) of the written proof
(Dirichlet's theorem and quadratic reciprocity), with `17^800` in place of `17^198` and no
minimality requirement. -/
theorem exists_lps_prime :
    ∃ q : ℕ, q.Prime ∧ 17 ^ 800 < q ∧ 17 ^ 2 < q ∧ q % 4 = 1 ∧ IsSquare ((17 : ℕ) : ZMod q) := by
  obtain ⟨q, hq, hlt, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := 68) (17 ^ 800) (by norm_num)
  have h68 : q % 68 = 1 := by
    have := hmod
    unfold Nat.ModEq at this
    simpa using this
  have h4 : q % 4 = 1 := by omega
  have h17 : q % 17 = 1 := by omega
  refine ⟨q, hq, hlt, lt_trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)) hlt, h4, ?_⟩
  have := Fact.mk hq
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hq2 : q ≠ 2 := by omega
  -- quadratic reciprocity with `17 ≡ 1 (mod 4)`
  have key := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 17) (q := q) (by norm_num) hq2
  refine key.mp ?_
  have : ((q : ℕ) : ZMod 17) = 1 := by
    rw [ZMod.natCast_eq_iff]
    exact ⟨q / 17, by rw [ZMod.val_one]; omega⟩
  rw [this]
  exact ⟨1, by ring⟩

/-- The girth bound of Section 2.3 of the written proof, with `1452` in place of `396`. -/
theorem girth_of_logb {q : ℕ} (hq : 17 ^ 800 < q) {L : ℕ}
    (hL : 2 * Real.logb 17 q ≤ L) : 1452 < L := by
  have hq0 : (0 : ℝ) < q := by
    have : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
    exact_mod_cast this
  have h1 : ((800 : ℕ) : ℝ) < Real.logb 17 q := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) hq0, Real.rpow_natCast]
    exact_mod_cast hq
  have h2 : (1452 : ℝ) < L := by
    push_cast at h1
    linarith
  exact_mod_cast h2

/-- Property (B1) of Section 2.3 of the written proof. -/
theorem posDef_one_add_smul_adj {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.IsSymm)
    (hspec : ∀ (μ : ℝ) (x : n → ℝ), x ≠ 0 → A *ᵥ x = μ • x →
      μ = 18 ∨ |μ| ≤ 2 * Real.sqrt 17) :
    (1 + (1 / 9 : ℝ) • A).PosDef := by
  have hH : (1 + (1 / 9 : ℝ) • A).IsHermitian :=
    isHermitian_iff_isSymm.mpr (isSymm_one.add (hA.smul _))
  rw [hH.posDef_iff_eigenvalues_pos]
  intro i
  set μ := hH.eigenvalues i
  have hv := hH.mulVec_eigenvectorBasis i
  have hv0 : hH.eigenvectorBasis i ≠ 0 := (hH.eigenvectorBasis).orthonormal.ne_zero i
  set v : n → ℝ := ⇑(hH.eigenvectorBasis i) with hvdef
  have hne : v ≠ 0 := by
    intro h
    apply hv0
    ext k
    exact congrFun h k
  have hAv : A *ᵥ v = (9 * (μ - 1)) • v := by
    rw [add_mulVec, one_mulVec, smul_mulVec] at hv
    ext k
    have := congrFun hv k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linarith
  have hs : Real.sqrt 17 < 9 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rcases hspec _ _ hne hAv with h | h
  · linarith
  · have := (abs_le.mp h).1
    linarith

/-- The prime `5` is a square modulo `29`: `11 ^ 2 = 121 = 4 · 29 + 5`. -/
private theorem five_sq_mod_29 : IsSquare ((5 : ℕ) : ZMod 29) := ⟨11, by decide⟩

/-- For `p = 5` and `q = 29` the cited statement `LPSRamanujan` gives a `6`-regular graph on `12180`
vertices. -/
theorem lpsRamanujan_pos (h : LPSRamanujan) :
    ∃ G : SimpleGraph (Fin 12180), ∀ v, (G.neighborSet v).ncard = 6 := by
  obtain ⟨G, hG, -, -⟩ := h 5 29 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) five_sq_mod_29
  exact ⟨G, hG⟩

/-- No graph on `12180` vertices is `12180`-regular: a vertex is not its own neighbour. -/
private theorem no_full_regular :
    ¬ ∃ G : SimpleGraph (Fin 12180), ∀ v, (G.neighborSet v).ncard = 12180 := by
  rintro ⟨G, hG⟩
  have h1 := hG 0
  have h2 : (G.neighborSet 0).ncard < 12180 := by
    have : G.neighborSet 0 ⊆ (Set.univ \ {0}) := fun x hx => ⟨trivial, fun h => by
      rw [Set.mem_singleton_iff] at h; subst h; exact G.ne_of_adj hx rfl⟩
    calc (G.neighborSet 0).ncard ≤ (Set.univ \ {(0 : Fin 12180)}).ncard := Set.ncard_le_ncard this
      _ < 12180 := by
        rw [Set.ncard_sdiff (by simp), Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        simp
  omega

/-- `LPSRamanujan` cannot be combined with a graph on `q(q² - 1)/2 = 12180` vertices whose
degree is `12180` instead of `p + 1 = 6`. -/
theorem lpsRamanujan_neg :
    ¬ (LPSRamanujan ∧ ∃ G : SimpleGraph (Fin 12180), ∀ v, (G.neighborSet v).ncard = 12180) :=
  fun h => no_full_regular h.2

end BaseGraph

end FactorWidthTwoPptChannelCompositions
