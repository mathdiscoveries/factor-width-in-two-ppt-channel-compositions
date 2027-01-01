/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Main
public import FactorWidthTwoPptChannelCompositions.BaseGraph.Ramanujan
public import FactorWidthTwoPptChannelCompositions.BaseGraph.Size
public import FactorWidthTwoPptChannelCompositions.ChoiFacts.Converse
public import FactorWidthTwoPptChannelCompositions.ConeFacts.Extra
public import FactorWidthTwoPptChannelCompositions.Extract.Cycles
public import FactorWidthTwoPptChannelCompositions.Extract.Dual
public import FactorWidthTwoPptChannelCompositions.Extract.Allowed
public import FactorWidthTwoPptChannelCompositions.Gap.Appendix
public import FactorWidthTwoPptChannelCompositions.Gap.Active
public import FactorWidthTwoPptChannelCompositions.Sanity

/-! # Factor width in compositions of two PPT DOC channels

The library: the main theorems (`Main`), with everything they rest on; the parts of the written
proof that the main theorems do not use (`BaseGraph.Ramanujan`, `BaseGraph.Size`, `ConeFacts.Extra`,
`Extract.Cycles`, `Extract.Dual`, `Extract.Allowed`, `Gap.Appendix` through `Gap.Active`); and the sanity checks (`Sanity`). -/
