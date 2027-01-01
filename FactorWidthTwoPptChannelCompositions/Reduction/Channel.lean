/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Reduction.Lits
public import FactorWidthTwoPptChannelCompositions.Reduction.Approx
public import FactorWidthTwoPptChannelCompositions.Encoding.Main
public import FactorWidthTwoPptChannelCompositions.Channel.Correct

/-! # Theorem C

Section 5 of the written proof: given Håstad's theorem and a seed of order `m`, distinguishing
TCP width at most `k` from TCP width greater than `(1 + 1/256) k` for the composition of two
rational real DOC channels is NP-hard under polynomial-time many-one reductions, under the promise
`DOCPairInstance.Promise m`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions

open scoped ENNReal

/-- Theorem C of the written proof, for a given seed. -/
theorem tcp_gap_np_hard (S : Seed) (hH : HastadE3SAT) :
    PromiseNPHard encDOCPair (fun I => tcpWidth (I.first.comp I.second) ≤ I.k)
      (fun I => (1 + 1 / 256 : ℝ≥0∞) * I.k < tcpWidth (I.first.comp I.second))
      (DOCPairInstance.Promise S.m) := by
  obtain ⟨c₀, κ, C₁₁, C₁₃, C₆, h0, h11, h13, h6, hα, hE⟩ := encode_constants S
  obtain ⟨f, hf, hfs⟩ := exists_alphaApprox S
  let K : Channel.Consts := ⟨c₀, κ, C₁₁, C₁₃, ⌈C₆⌉₊, f, hf⟩
  have hK : Channel.Good S K C₆ := ⟨h0, h11, h13, h6, Nat.le_ceil C₆, hα, hfs, hE⟩
  have hm : 1 ≤ S.m := by have := S.three_le; omega
  refine promiseNPHard_of_lits hH encDOCPair _ _ _
    (fun L => if L.length / 3 = 0 then Channel.idPair S.m else Channel.mainInst S K L) ?_ ?_ ?_
  · refine (PolyTime.ite (p := fun L : List (ℕ × Bool) => L.length / 3 = 0)
      (by with_reducible_and_instances fun_prop) (PolyTime.const' (encDOCPair (Channel.idPair S.m)))
      (Channel.polyTime_encDOCPair_mainInst (S := S) (K := K))).congr fun L => ?_
    split_ifs <;> rfl
  · intro L h3 hsat
    by_cases hM : L.length / 3 = 0
    · rw [ite_eq_left hM]
      exact Channel.idPair_props S.m hm
    · rw [ite_eq_right hM]
      obtain ⟨hP, hY, -⟩ := Channel.mainInst_props L h3 (by omega) hK
      exact ⟨hP, hY hsat⟩
  · intro L h3 hno
    have hM : ¬ L.length / 3 = 0 := by have := hno.1; omega
    rw [ite_eq_right hM]
    obtain ⟨hP, -, hN⟩ := Channel.mainInst_props L h3 (by omega) hK
    exact ⟨hP, hN hno⟩

end FactorWidthTwoPptChannelCompositions
