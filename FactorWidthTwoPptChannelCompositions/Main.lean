/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Seed.Exists
public import FactorWidthTwoPptChannelCompositions.Encoding.TheoremA
public import FactorWidthTwoPptChannelCompositions.Growth
public import FactorWidthTwoPptChannelCompositions.Reduction.FWHard
public import FactorWidthTwoPptChannelCompositions.Reduction.Channel

/-! # The main theorems

The six theorems of `Challenge.lean`, proved from Lemma 1.3 (`docMap_comp_eq`), the existence of
a seed (`exists_seed`, Section 2), Theorem A for a seed (`encoding_of_seed`), linear growth for an
integer `m ≥ 3` with the property of Theorem A (`Growth.growth_of_encoding`), Theorem B
(`fw_gap_np_hard_ge_proof`) and Theorem C for a seed (`tcp_gap_np_hard`). -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions

open Matrix
open scoped ENNReal ComplexOrder

/-! ## Statements

In all statements `Φ₁ = docMap T₁` is applied last and `Φ₂ = docMap T₂` first, so the composite
map is `docMap T₁ ∘ docMap T₂`, whose triple is `T₁.comp T₂` (`docMap_comp`). -/

/-- **Composition.** The DOC map of `T.comp S` is `docMap T ∘ docMap S`. -/
theorem docMap_comp {d : ℕ} (T S : DOCTriple d) : docMap (T.comp S) = docMap T ∘ docMap S :=
  docMap_comp_eq T S

/-- **Theorem A (exact encoding).** There is an integer `m ≥ 3` such that for every `n ≥ 1` and every real
positive semidefinite `n × n` matrix `X` there are two real DOC triples `T₁`, `T₂` of order `2mn`
in the symmetric convention with the following properties: `docMap T₁` and `docMap T₂` are
quantum channels with positive definite Choi matrices and positive definite partially transposed
Choi matrices; `docMap T₁ ∘ docMap T₂` is entanglement breaking; the coherence matrices of `T₁`,
of `T₂` and of the composite triple `T₁.comp T₂` have factor width at most `m`; and the TCP
width `w` of `T₁.comp T₂` satisfies `fw X ≤ w ≤ max m (fw X)`, so that `w = fw X` when
`m ≤ fw X`. -/
theorem encoding : ∃ m : ℕ, 3 ≤ m ∧
    ∀ n : ℕ, 1 ≤ n → ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef →
      ∃ T₁ T₂ : DOCTriple (2 * m * n), T₁.IsRealDOC ∧ T₂.IsRealDOC ∧
        IsChannel (docMap T₁) ∧ IsChannel (docMap T₂) ∧
        IsStrictPPT (docMap T₁) ∧ IsStrictPPT (docMap T₂) ∧
        IsEntanglementBreaking (docMap T₁ ∘ docMap T₂) ∧
        fw T₁.B ≤ m ∧ fw T₁.C ≤ m ∧ fw T₂.B ≤ m ∧ fw T₂.C ≤ m ∧
        fw (T₁.comp T₂).B ≤ m ∧ fw (T₁.comp T₂).C ≤ m ∧
        fw X ≤ tcpWidth (T₁.comp T₂) ∧ tcpWidth (T₁.comp T₂) ≤ max (m : ℕ∞) (fw X) ∧
        ((m : ℕ∞) ≤ fw X → tcpWidth (T₁.comp T₂) = fw X) := by
  obtain ⟨S⟩ := exists_seed
  exact ⟨S.m, S.three_le, encoding_of_seed S⟩

/-- **Linear growth.** There is an integer `m ≥ 3` with three properties.
1. The encoding of `encoding` holds with this `m`.
2. For every `k ≥ m` there are two real DOC triples of order `2mk` whose maps are strictly PPT
   quantum channels, whose composition is entanglement breaking and has TCP width exactly `k`, and
   whose composite coherence matrices have factor width at most `m`.
3. For every order `d` there is a largest TCP width `w` of an entanglement-breaking composition of
   two PPT real DOC maps of order `d` (the largest element of `compWidths d`). It satisfies
   `w ≤ d`, and `⌊d / (2m)⌋ ≤ w` if `d ≥ 2m²`. The division `d / (2 * m)` is that of natural
   numbers, which rounds down. -/
theorem linear_growth : ∃ m : ℕ, 3 ≤ m ∧
    (∀ n : ℕ, 1 ≤ n → ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef →
      ∃ T₁ T₂ : DOCTriple (2 * m * n), T₁.IsRealDOC ∧ T₂.IsRealDOC ∧
        IsChannel (docMap T₁) ∧ IsChannel (docMap T₂) ∧
        IsStrictPPT (docMap T₁) ∧ IsStrictPPT (docMap T₂) ∧
        IsEntanglementBreaking (docMap T₁ ∘ docMap T₂) ∧
        fw T₁.B ≤ m ∧ fw T₁.C ≤ m ∧ fw T₂.B ≤ m ∧ fw T₂.C ≤ m ∧
        fw (T₁.comp T₂).B ≤ m ∧ fw (T₁.comp T₂).C ≤ m ∧
        fw X ≤ tcpWidth (T₁.comp T₂) ∧ tcpWidth (T₁.comp T₂) ≤ max (m : ℕ∞) (fw X) ∧
        ((m : ℕ∞) ≤ fw X → tcpWidth (T₁.comp T₂) = fw X)) ∧
    (∀ k : ℕ, m ≤ k → ∃ T₁ T₂ : DOCTriple (2 * m * k), T₁.IsRealDOC ∧ T₂.IsRealDOC ∧
      IsChannel (docMap T₁) ∧ IsChannel (docMap T₂) ∧
      IsStrictPPT (docMap T₁) ∧ IsStrictPPT (docMap T₂) ∧
      IsEntanglementBreaking (docMap T₁ ∘ docMap T₂) ∧
      fw (T₁.comp T₂).B ≤ m ∧ fw (T₁.comp T₂).C ≤ m ∧ tcpWidth (T₁.comp T₂) = k) ∧
    ∀ d : ℕ, ∃ w : ℕ, IsGreatest (compWidths d) (w : ℕ∞) ∧ w ≤ d ∧
      (2 * m ^ 2 ≤ d → d / (2 * m) ≤ w) := by
  obtain ⟨S⟩ := exists_seed
  exact ⟨S.m, S.three_le, encoding_of_seed S,
    Growth.growth_of_encoding S.three_le (encoding_of_seed S)⟩

/-- **Theorem B (factor width).** Assume Håstad's theorem (`HastadE3SAT`). Given a rational
matrix `X` and a number `k`, it is NP-hard under polynomial-time many-one reductions to
distinguish `fw X ≤ k` from `fw X > (1 + 1/256) k`, under the promise that `X` is positive
semidefinite. -/
theorem fw_gap_np_hard (hH : HastadE3SAT) :
    PromiseNPHard encFW (fun I => fw (I.X.map ((↑) : ℚ → ℝ)) ≤ I.k)
      (fun I => (1 + 1 / 256 : ℝ≥0∞) * I.k < fw (I.X.map ((↑) : ℚ → ℝ)))
      (fun I => (I.X.map ((↑) : ℚ → ℝ)).PosSemidef) := by
  have h := fw_gap_np_hard_ge_proof hH 0
  intro L hL
  obtain ⟨f, hf, hf'⟩ := h L hL
  exact ⟨f, hf, fun x => ⟨(hf' x).1.1, (hf' x).2⟩⟩

/-- **Theorem B with a lower bound on `k`.** Assume Håstad's theorem (`HastadE3SAT`). For every
number `kmin`, the problem of `fw_gap_np_hard` stays NP-hard under the promise that `X` is
positive semidefinite and `kmin ≤ k`. -/
theorem fw_gap_np_hard_ge (hH : HastadE3SAT) (kmin : ℕ) :
    PromiseNPHard encFW (fun I => fw (I.X.map ((↑) : ℚ → ℝ)) ≤ I.k)
      (fun I => (1 + 1 / 256 : ℝ≥0∞) * I.k < fw (I.X.map ((↑) : ℚ → ℝ)))
      (fun I => (I.X.map ((↑) : ℚ → ℝ)).PosSemidef ∧ kmin ≤ I.k) :=
  fw_gap_np_hard_ge_proof hH kmin

/-- **The whole result.** Assume Håstad's theorem (`HastadE3SAT`). There is an integer `m ≥ 3` with three
properties.
1. The encoding of `encoding` with this `m`: for every `n ≥ 1` and every real positive
   semidefinite `n × n` matrix `X`, two real DOC triples of order `2mn` whose maps are strictly
   PPT quantum channels, with entanglement-breaking composition, coherence matrices (of both
   triples and of the composite triple) of factor width at most `m`, and composite TCP width `w`
   with `fw X ≤ w ≤ max m (fw X)`.
2. Distinguishing `fw X ≤ k` from `fw X > (1 + 1/256) k` for rational positive semidefinite `X`
   is NP-hard under polynomial-time many-one reductions.
3. Given two triples of rational matrices and a number `k`, distinguishing TCP width at most `k`
   from TCP width greater than `(1 + 1/256) k` for the composite triple is NP-hard under
   polynomial-time many-one reductions, under the promise `DOCPairInstance.Promise m`: both
   triples are real DOC triples whose maps are strictly PPT quantum channels, their composition is
   entanglement breaking, both composite coherence matrices have factor width at most `m`, and
   `m ≤ k`. -/
theorem doc_fw_encoding_gap_np_hard (hH : HastadE3SAT) :
    ∃ m : ℕ, 3 ≤ m ∧
      (∀ n : ℕ, 1 ≤ n → ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef →
        ∃ T₁ T₂ : DOCTriple (2 * m * n), T₁.IsRealDOC ∧ T₂.IsRealDOC ∧
          IsChannel (docMap T₁) ∧ IsChannel (docMap T₂) ∧
          IsStrictPPT (docMap T₁) ∧ IsStrictPPT (docMap T₂) ∧
          IsEntanglementBreaking (docMap T₁ ∘ docMap T₂) ∧
          fw T₁.B ≤ m ∧ fw T₁.C ≤ m ∧ fw T₂.B ≤ m ∧ fw T₂.C ≤ m ∧
          fw (T₁.comp T₂).B ≤ m ∧ fw (T₁.comp T₂).C ≤ m ∧
          fw X ≤ tcpWidth (T₁.comp T₂) ∧ tcpWidth (T₁.comp T₂) ≤ max (m : ℕ∞) (fw X)) ∧
      PromiseNPHard encFW (fun I => fw (I.X.map ((↑) : ℚ → ℝ)) ≤ I.k)
        (fun I => (1 + 1 / 256 : ℝ≥0∞) * I.k < fw (I.X.map ((↑) : ℚ → ℝ)))
        (fun I => (I.X.map ((↑) : ℚ → ℝ)).PosSemidef) ∧
      PromiseNPHard encDOCPair (fun I => tcpWidth (I.first.comp I.second) ≤ I.k)
        (fun I => (1 + 1 / 256 : ℝ≥0∞) * I.k < tcpWidth (I.first.comp I.second))
        (DOCPairInstance.Promise m) := by
  obtain ⟨S⟩ := exists_seed
  refine ⟨S.m, S.three_le, fun n hn X hX => ?_, fw_gap_np_hard hH, tcp_gap_np_hard S hH⟩
  obtain ⟨T₁, T₂, h⟩ := encoding_of_seed S n hn X hX
  exact ⟨T₁, T₂, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end FactorWidthTwoPptChannelCompositions
