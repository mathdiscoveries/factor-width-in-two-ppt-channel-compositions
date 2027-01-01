/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Encode.Triples
public import FactorWidthTwoPptChannelCompositions.Encode.Upper
public import FactorWidthTwoPptChannelCompositions.Encode.Lower
public import FactorWidthTwoPptChannelCompositions.Encode.Constants

/-! # The two channel triples

How the pieces combine (Section 3.6 of the written proof, for the triples of Lemma 3.4): the
triples `finalOuter`, `finalInner` and their composite written over `Idx n m`, and the
un-normalization `T″ = (P̂ + Ñ, V̂ + dg Ñ, V̂ + dg Ñ)` of a TCP decomposition of the composite,
with `Ñ_ij = N_ij / ((1 - ε)² g'_j²)`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Encode

open Matrix

variable (S : Seed) {n : ℕ}

/-- Counts the indices, for the dimension `d = 2 m n` of the mixing in Lemma 3.4. -/
theorem card_idx (n m : ℕ) : Fintype.card (Idx n m) = 2 * m * n := by
  simp [Idx, Fintype.card_sum, Fintype.card_prod]; ring

/-- Unfolds the outer channel triple for Lemma 3.4. -/
theorem finalOuter_eq (t s : ℝ) (g : Idx n S.m → ℝ) (ε : ℝ) :
    finalOuter S n t s g ε =
      ⟨(mixPop (2 * S.m * n) ε (outerBase (encA S n t s) (encL S n s) g).1).submatrix
          (idxEquiv n S.m).symm (idxEquiv n S.m).symm,
        (mixCoh (2 * S.m * n) ε (outerBase (encA S n t s) (encL S n s) g).2).submatrix
          (idxEquiv n S.m).symm (idxEquiv n S.m).symm,
        (mixCoh (2 * S.m * n) ε (outerBase (encA S n t s) (encL S n s) g).2).submatrix
          (idxEquiv n S.m).symm (idxEquiv n S.m).symm⟩ :=
  mixDelta_reindex (idxEquiv n S.m) ε _ _

/-- Unfolds the inner channel triple for Lemma 3.4. -/
theorem finalInner_eq (Xb : Matrix (Fin n) (Fin n) ℝ) (t α' s : ℝ) (κ : ℕ)
    (g g' : Idx n S.m → ℝ) (ε : ℝ) :
    finalInner S n Xb t α' s κ g g' ε =
      ⟨(mixPop (2 * S.m * n) ε (innerBase (encD S n Xb t α' s κ) (encE S n Xb s) g g').1).submatrix
          (idxEquiv n S.m).symm (idxEquiv n S.m).symm,
        (mixCoh (2 * S.m * n) ε
          (innerBase (encD S n Xb t α' s κ) (encE S n Xb s) g g').2).submatrix
          (idxEquiv n S.m).symm (idxEquiv n S.m).symm,
        (mixCoh (2 * S.m * n) ε
          (innerBase (encD S n Xb t α' s κ) (encE S n Xb s) g g').2).submatrix
          (idxEquiv n S.m).symm (idxEquiv n S.m).symm⟩ :=
  mixDelta_reindex (idxEquiv n S.m) ε _ _

/-- Section 3.6 of the written proof: all the properties `EncodingProps` of the two channel
triples, for `s` satisfying the smallness conditions guaranteed by the choice of `c₀`, a noise
level small enough that `Ñ ≤ t²`, and the conclusion of the extraction (Lemma 3.3) for the
constant `C₀ = cZero S κ`. -/
theorem encodingProps_of (hn : 1 ≤ n) {Xb : Matrix (Fin n) (Fin n) ℝ} (hX : Xb.PosSemidef)
    (hX1 : ∀ a, Xb a a ≤ 1) {t α' s cE ν ε err : ℝ} (κ : ℕ) (g g' : Idx n S.m → ℝ)
    (ht : 0 < t) (ht1 : t ≤ 1) (hα : S.α ≤ α') (hα1 : α' ≤ S.α + 1) (hs : 0 ≤ s)
    (hsL : ((n : ℝ) - 1) * s ≤ S.δ) (hsE : ((n : ℝ) - 1) * s ≤ cE)
    (hsV : ((n : ℝ) - 1) * (2 * s ^ 2) ≤ cE) (hsR : ((n : ℝ) - 1) * s ^ 2 ≤ S.α)
    (hs2 : 2 * s ^ 2 ≤ s) (hs1 : s ≤ 1)
    (hc : ∀ x : Fin S.m → ℝ, cE * x S.p ^ 2 ≤ x ⬝ᵥ S.E.map ((↑) : ℚ → ℝ) *ᵥ x)
    (hκ : ∀ z v, S.E z v ≠ 0 → colTot S + S.α + 1 ≤ κ * |(S.E z v : ℝ)|)
    (hν : 0 ≤ ν) (hν2 : ν ≤ 1 / 2) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hg : ∀ j, 0 < g j) (hg' : ∀ j, 0 < g' j)
    (hcg : ∀ j, 1 - ν ≤ colSum (encA S n t s) j * g j ^ 2 ∧
      colSum (encA S n t s) j * g j ^ 2 ≤ 1)
    (hfg : ∀ j, 1 - ν ≤ fVec (encD S n Xb t α' s κ) g j * g' j ^ 2 ∧
      fVec (encD S n Xb t α' s κ) g j * g' j ^ 2 ≤ 1)
    (hsmall : ∀ i j, (ν + ε) * (2 * colSum (encA S n t s) i * encD S n Xb t α' s κ i j +
      4 * fVec (encD S n Xb t α' s κ) g j) ≤ (1 - ε) ^ 2 * t ^ 2)
    (hext : ∀ k : ℕ, 1 ≤ k → ∀ (r : ℕ) (x y : Fin r → Idx n S.m → ℂ),
      r ≤ 5 * Fintype.card (Idx n S.m) ^ 2 + 1 →
      (∀ l, (Finset.univ.filter fun i => x l i ≠ 0 ∨ y l i ≠ 0).card ≤ k) →
      (∀ a i j, i ≠ j → ∑ l, ‖x l (.inl (a, i))‖ ^ 2 * ‖y l (.inl (a, j))‖ ^ 2 ≤
        cZero S κ * t ^ S.h i j) →
      (∀ a b i, a ≠ b → i ≠ S.p → ∑ l, ‖x l (.inl (a, i))‖ ^ 2 * ‖y l (.inl (b, S.p))‖ ^ 2 ≤
        cZero S κ * t ^ S.h i S.p) →
      (∀ a b j, a ≠ b → j ≠ S.p → ∑ l, ‖x l (.inl (b, S.p))‖ ^ 2 * ‖y l (.inl (a, j))‖ ^ 2 ≤
        cZero S κ * t ^ S.h S.p j) →
      (∀ a b i j, a ≠ b → i ≠ S.p → j ≠ S.p →
        ∑ l, ‖x l (.inl (a, i))‖ ^ 2 * ‖y l (.inl (b, j))‖ ^ 2 ≤ t ^ 2) →
      (∀ u v, ‖∑ l, x l (.inl u) * y l (.inl u) * star (x l (.inl v) * y l (.inl v)) -
        ((vMain S n Xb α' (2 * s ^ 2) u v : ℝ) : ℂ)‖ ≤ t ^ 2) →
      ∃ Xh ∈ FW n k, ∀ a b, |Xh a b - Xb a b| ≤ err) :
    EncodingProps S.m n Xb err (finalOuter S n t s g ε) (finalInner S n Xb t α' s κ g g' ε) := by
  classical
  set d := 2 * S.m * n with hd
  set e := idxEquiv n S.m with he
  set Ah := encA S n t s with hAh
  set Lh := encL S n s with hLh
  set Dh := encD S n Xb t α' s κ with hDh
  set Eh := encE S n Xb s with hEh
  set Vh := encV S Xb α' s with hVh
  set O := outerBase Ah Lh g with hO
  set I := innerBase Dh Eh g g' with hI
  have hcard : Fintype.card (Idx n S.m) = d := card_idx n S.m
  have hm3 := S.three_le
  have hdpos : 0 < d := by simp only [hd]; positivity
  have hα0 : 0 ≤ α' := by linarith [S.α_pos]
  have hε1 : ε ≤ 1 := by linarith
  have hsR' : ((n : ℝ) - 1) * s ^ 2 ≤ α' := by linarith
  have hppt1 : PPTPair Ah Lh := encOuter_ppt S ht hs hsL
  have hppt2 : PPTPair Dh Eh := encInner_ppt S hX hX1 κ ht hs hα0 hc hsE hsR'
  obtain ⟨hOp, hOc⟩ := outerBase_ppt Ah Lh g hppt1 hg fun j => (hcg j).2
  obtain ⟨hIp, hIc⟩ := innerBase_ppt Dh Eh g g' hppt2 hg hg' fun j => (hfg j).2
  have mixO := mix_props hdpos e O.1 O.2 hOp hOc hε hε1
  have mixI := mix_props hdpos e I.1 I.2 hIp hIc hε hε1
  obtain ⟨hNcol, hN0, hNle⟩ := noise_bounds Ah Lh Dh Eh g g' hcard hdpos hν hν2 hε.le hε1
    hppt1.2.2.1 hppt2.2.2.1 hg hg' hcg hfg
  set M := mixPop d ε O.1 * mixPop d ε I.1 with hM
  set N := M - (1 - ε) ^ 2 • (Ah * Dh * diagonal fun j => g' j ^ 2) with hN
  set Y := (1 - ε) ^ 2 • (diagonal g' * Vh * diagonal g') + diagonal fun i => N i i with hY
  have hY' : compCoh M (mixCoh d ε O.2) (mixCoh d ε I.2) = Y :=
    compCoh_eq Ah Lh Dh Eh Vh g g' hg (fun x => encV_diag S Xb t α' s κ x)
      (fun x y hxy => encV_off S Xb α' s x y hxy)
  have hcomp : (finalOuter S n t s g ε).comp (finalInner S n Xb t α' s κ g g' ε) =
      ⟨M.submatrix e.symm e.symm, Y.submatrix e.symm e.symm, Y.submatrix e.symm e.symm⟩ := by
    rw [finalOuter_eq, finalInner_eq, comp_reindex _ _ _ _ _ (mixCoh_symm hIp.1), hY']
  have hPnn : ∀ x y, 0 ≤ (Ah * Dh) x y := fun x y =>
    Finset.sum_nonneg fun z _ => mul_nonneg (hppt1.2.2.1 _ _) (hppt2.2.2.1 _ _)
  have hMeq : M = (1 - ε) ^ 2 • (Ah * Dh * diagonal fun j => g' j ^ 2) + N := by
    rw [hN]; abel
  -- the coherence of the composite is in `FW_m`
  have hVm : Vh ∈ GFW (Idx n S.m) S.m := encV_mem S hX hX1 hα0 hc hsV
  have hYm : Y ∈ GFW (Idx n S.m) S.m :=
    GFW_add_mem (GFW_smul_mem ((GFW_diag_congr_iff Vh g' hg').mpr hVm) (sq_nonneg _))
      (GFW_mono (by omega) (GFW_diagonal _ fun i => hN0 i i))
  -- the upper bound
  have hupper : ∀ k : ℕ, 2 ≤ k → Xb ∈ FW n k →
      InTCP (max k S.m) ((finalOuter S n t s g ε).comp (finalInner S n Xb t α' s κ g g' ε)) := by
    intro k hk hXk
    rw [hcomp, inTCP_iff, GInTCP_reindex_iff, hMeq]
    have hT := encT_inTCP S hk hXk hX1 κ ht ht1 hs hs2 hα hα1 hκ hPnn
    have h1 := GInTCP_smul ((GInTCP_filter_iff _ _ _ g' hg').mpr hT) (sq_nonneg (1 - ε))
    exact GInTCP_add h1 (GInTCP_mono (le_max_of_le_left hk : 2 ≤ max k S.m)
      (GInTCP_diag N hN0))
  refine ⟨mixO.1, mixI.1, rfl, rfl, mixO.2.1, mixI.2.1, mixO.2.2, mixI.2.2, ?_, ?_, ?_, ?_, ?_,
    ?_, hupper, ?_⟩
  · -- entanglement breaking
    refine isEntanglementBreaking_of_inTCP _ (hupper (max n 2) (le_max_right _ _) ?_)
    exact GFW_mono (le_max_left _ _) (by simpa using GFW_of_posSemidef hX)
  · rw [fw_le_iff, finalOuter_eq, FW_eq_GFW]
    refine (GFW_reindex_iff (idxEquiv n S.m) _).mpr ?_
    exact mixCoh_outer_mem (by omega) hε1 hε.le Ah Lh g hg (fun j => (hcg j).2)
      (encL_mem S hs hsL)
  · rw [fw_le_iff, finalInner_eq, FW_eq_GFW]
    refine (GFW_reindex_iff (idxEquiv n S.m) _).mpr ?_
    exact mixCoh_inner_mem (by omega) hε1 hε.le Dh Eh g g' hg hg' (fun j => (hfg j).2)
      (encE_mem S hX hX1 hs hc hsE)
  · rw [fw_le_iff, hcomp, FW_eq_GFW]
    exact (GFW_reindex_iff e _).mpr hYm
  · rw [fw_le_iff, hcomp, FW_eq_GFW]
    exact (GFW_reindex_iff e _).mpr hYm
  · intro j
    rw [hcomp]
    exact (Equiv.sum_comp e.symm (fun x => M x (e.symm j))).trans (hNcol _)
  · -- the lower bound
    intro k hk hT
    rw [hcomp, inTCP_iff, GInTCP_reindex_iff] at hT
    set Nt : Matrix (Idx n S.m) (Idx n S.m) ℝ :=
      Matrix.of fun i j => N i j / ((1 - ε) ^ 2 * g' j ^ 2) with hNt
    have h1ε : 0 < (1 - ε) ^ 2 := pow_pos (by linarith) 2
    have hNt0 : ∀ i j, 0 ≤ Nt i j := fun i j => by
      simp only [hNt, of_apply]
      exact div_nonneg (hN0 i j) (by have := hg' j; positivity)
    have hNt1 : ∀ i j, Nt i j ≤ t ^ 2 := fun i j => by
      simp only [hNt, of_apply]
      have hgj : 0 < g' j ^ 2 := by have := hg' j; positivity
      rw [div_le_iff₀ (by positivity)]
      calc N i j ≤ g' j ^ 2 * (ν + ε) * (2 * colSum Ah i * Dh i j + 4 * fVec Dh g j) := hNle i j
        _ = g' j ^ 2 * ((ν + ε) * (2 * colSum Ah i * Dh i j + 4 * fVec Dh g j)) := by ring
        _ ≤ g' j ^ 2 * ((1 - ε) ^ 2 * t ^ 2) := mul_le_mul_of_nonneg_left (hsmall i j) hgj.le
        _ = t ^ 2 * ((1 - ε) ^ 2 * g' j ^ 2) := by ring
    have hA2 : M = ((1 - ε) ^ 2 • (Ah * Dh + Nt)) * diagonal fun j => g' j ^ 2 := by
      rw [hMeq]
      ext i j
      have hgj : g' j ≠ 0 := (hg' j).ne'
      have h1ne : (1 - ε) ^ 2 ≠ 0 := h1ε.ne'
      simp only [Matrix.add_apply, Matrix.smul_apply, mul_diagonal, smul_eq_mul, hNt, of_apply]
      field_simp
      rw [mul_add, mul_div_cancel₀ _ h1ne]; ring
    have hB2 : Y = diagonal g' * ((1 - ε) ^ 2 • (Vh + diagonal fun i => Nt i i)) *
        diagonal g' := by
      ext i j
      have hgi : g' i ≠ 0 := (hg' i).ne'
      simp only [hY, Matrix.add_apply, Matrix.smul_apply, mul_diagonal, diagonal_mul,
        smul_eq_mul, diagonal_apply, hNt, of_apply]
      have h1ne : (1 - ε) ^ 2 ≠ 0 := h1ε.ne'
      split_ifs with h
      · subst h; field_simp
        rw [mul_add, mul_div_cancel₀ _ h1ne]; ring
      · ring
    rw [hA2, hB2] at hT
    have hT2 := GInTCP_smul ((GInTCP_filter_iff _ _ _ g' hg').mp hT) (inv_nonneg.mpr h1ε.le)
    simp only [smul_smul, inv_mul_cancel₀ h1ε.ne', one_smul] at hT2
    obtain ⟨r, x, y, hr, hsupp, hA, hB, -⟩ := GInTCP.exists_few hT2
    obtain ⟨b1, b2, b3, b4⟩ := pop_bounds S (Xb := Xb) (α' := α') κ ht ht1 hs hs1 Nt hNt1
    refine hext k hk r x y hr hsupp (fun a i j hij => ?_) (fun a b i hab hi => ?_)
      (fun a b j hab hj => ?_) (fun a b i j hab hi hj => ?_) (fun u v => ?_)
    · rw [← hA]; exact b1 a i j hij
    · rw [← hA]; exact b2 a b i hab hi
    · rw [← hA]; exact b3 a b j hab hj
    · rw [← hA]; exact b4 a b i j hab hi hj
    · rw [← hB]
      simp only [Matrix.add_apply, hVh, encV, fromBlocks_apply₁₁, diagonal_apply,
        Sum.inl.injEq]
      rw [Complex.ofReal_add, add_sub_cancel_left]
      split_ifs with huv
      · subst huv
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hNt0 _ _)]
        exact hNt1 _ _
      · simp; positivity

end FactorWidthTwoPptChannelCompositions.Encode
