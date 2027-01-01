/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Lift.Assemble
public import FactorWidthTwoPptChannelCompositions.Seed.BaseGraph
public import FactorWidthTwoPptChannelCompositions.Seed.Boundary

/-! # Existence of the seed

Section 2 of the written proof: a seed exists, from the base graph of `exists_baseGraph`, the
six-track lift with labels of `n₀` binary digits (`Lift.exists_preSeed_of_edges`) and the shift
`α`, the boundary matrix `Q` and its supporting functional of Lemma 2.8
(`exists_seed_of_preSeed`). -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions

/-- Section 2 of the written proof. -/
theorem exists_seed : Nonempty Seed := by
  obtain ⟨n₀, Ed, _, _, src, tgt, b, w, H, hinj, hb, hw, hsum, hB, hHs, hH1, hHe, hH⟩ :=
    exists_baseGraph
  obtain ⟨P⟩ := Lift.exists_preSeed_of_edges (h := n₀) src tgt hinj
    (fun e => (tgt e).isLt.trans Nat.lt_two_pow_self) b w hb hw hsum hB H hHs hH1 hHe hH
  obtain ⟨S, -⟩ := exists_seed_of_preSeed P
  exact ⟨S⟩

end FactorWidthTwoPptChannelCompositions
