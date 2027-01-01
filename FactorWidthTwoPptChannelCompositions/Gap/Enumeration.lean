/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Gap.Deletions

/-! # Appendix B, completeness of the enumeration

For every budget up to four times the clause count, the critical supports
and the reduced quadratics with exactly that many deletions have a common
attained minimum. This includes the floor budget of the factor-width test. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Gap
open Finset

variable (L : List (ℕ × Bool))
local notation "M" => (L.length / 3)
local notation "N" => (25 * M + 1)

/-- Lemma 4.2 with signs supplied directly. -/
theorem yes_of_signs (σ : ℕ × ℕ → ℤ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (h : ∀ c < M, ∑ i ∈ idxSet L M, clauseRow L c i * σ i = 0) :
    (yMat L).map ((↑) : ℚ → ℝ) ∈ FW N (12 * M + 1) := by
  apply yMat_yes'
  refine ⟨fun j => decide (σ (0, j) = -σ (1, 0)), fun c hc => ?_⟩
  exact Bool.eq_true_of_not_eq_false fun hf => lemma41b L M σ hσ c hc hf (h c hc)

/-- Critical supports for E extra coordinates. -/
def Critical (E : ℕ) (S : Finset (Fin N)) : Prop :=
  0 ∈ S ∧ S.card = 12 * M + 1 + E ∧
  ∀ j (hj : j < 12 * M), (⟨2 * j + 1, by omega⟩ : Fin N) ∈ S ∨
    (⟨2 * j + 2, by omega⟩ : Fin N) ∈ S

/-- Values enumerated by deleting slot pairs and clause terms in the reduced problem. -/
def trials (E : ℕ) : Set ℝ :=
  {r | ∃ D ⊆ range (4 * M), ∃ B ⊆ range M, D.card + B.card = E ∧
    ∃ σ : ℕ × ℕ → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧
    ∃ s : ℕ → ℝ, (∀ c, s c = 2 ∨ s c = 0 ∨ s c = -2) ∧
    ∃ w, reduced L D B σ s w = r}

variable (E : ℕ)

theorem critical_masks (S : Finset (Fin N)) (h : Critical L E S) :
    ∃ (P : ℕ → Prop) (_ : DecidablePred P) (D B : Finset ℕ),
      S = coordSet M P ∧ Classified M P D B ∧ D.card + B.card = E := by
  classical
  let P := fun x => x ∈ S.image Fin.val
  have hp (x : Fin N) : P x.val ↔ x ∈ S := by simp [P, Fin.val_inj]
  have e : S = coordSet M P := by ext x; simp [coordSet, hp]
  let D := (range (12 * M)).filter fun j => P (2 * j + 1) ∧ P (2 * j + 2)
  let B := (range M).filter fun c => P (24 * M + 1 + c)
  have hc : Classified M P D B := by
    refine ⟨(hp 0).mpr h.1, filter_subset .., filter_subset .., fun j hj => ⟨?_, ?_⟩, ?_⟩
    · exact (h.2.2 j hj).imp ((hp _).mpr) ((hp _).mpr)
    · simp [D, hj]
    · intro c hc; simp [B, hc]
  refine ⟨P, inferInstance, D, B, e, hc, ?_⟩
  have eq := classified_card M P D B hc
  rw [← e, h.2.1] at eq
  omega

theorem support_to_trial (hE : E ≤ 4 * M) (S : Finset (Fin N)) (h : Critical L E S) :
    ∃ r ∈ trials L E, r ≤ supportGamma L S := by
  obtain ⟨P, inst, D, B, rfl, hc, he⟩ := critical_masks L E S h
  obtain ⟨w, hw⟩ := gamma_attained L (coordSet M P)
  obtain ⟨σ, hσ, s, hs, hle⟩ := reduced_le L D B w
  have hcnt := deletion_count M D B hc.2.1 hc.2.2.1
  obtain ⟨A, ha, har, hac⟩ := exists_subsuperset_card_eq
    (show front M D ⊆ range (4 * M) from filter_subset ..)
    (show (front M D).card ≤ E - (freed M D B).card by omega) (by rw [card_range]; omega)
  refine ⟨_, ⟨A, har, freed M D B, filter_subset .., by omega, σ, hσ, s, hs, w, rfl⟩, ?_⟩
  rw [← hw]
  exact (reduced_anti L _ _ _ _ ha (Subset.refl _) σ s w).trans
    (hle.trans (best_sign_le L P D B hc w))

theorem trial_to_support (r : ℝ) (hr : r ∈ trials L E) :
    ∃ S, Critical L E S ∧ supportGamma L S ≤ r := by
  obtain ⟨D, hd, B, hb, he, σ, hσ, s, hs, v, rfl⟩ := hr
  obtain ⟨w, hw⟩ := reduced_ge L D B σ hσ s hs v
  obtain ⟨S, h0, hk, hp, eq⟩ := best_sign_exists L D B
    (hd.trans (range_mono (by omega))) hb w
  rw [he] at hk
  exact ⟨S, ⟨h0, hk, hp⟩, (gamma_le L S w).trans (eq.le.trans hw)⟩

theorem enumeration_min (hE : E ≤ 4 * M) :
    ∃ S, Critical L E S ∧ (∀ U, Critical L E U → supportGamma L S ≤ supportGamma L U) ∧
      IsLeast (trials L E) (supportGamma L S) := by
  classical
  let F := univ.filter (Critical L E)
  have hn : F.Nonempty := by
    obtain ⟨S, h0, hk, hp, -⟩ := best_sign_exists L (range E) ∅
      (range_mono (by omega)) (empty_subset _) 0
    exact ⟨S, mem_filter.mpr ⟨mem_univ _, h0, by simpa using hk, hp⟩⟩
  obtain ⟨S, hs, hmin⟩ := exists_min_image F (supportGamma L) hn
  have hc := (mem_filter.mp hs).2
  have hm : ∀ U, Critical L E U → supportGamma L S ≤ supportGamma L U :=
    fun U hu => hmin U (mem_filter.mpr ⟨mem_univ _, hu⟩)
  have hl : supportGamma L S ∈ lowerBounds (trials L E) := by
    intro r hr
    obtain ⟨U, hu, he⟩ := trial_to_support L E r hr
    exact (hm U hu).trans he
  obtain ⟨r, hr, he⟩ := support_to_trial L E hE S hc
  exact ⟨S, hc, hm, (le_antisymm (hl hr) he).symm ▸ hr, hl⟩

/-- At zero budget the copy and the reduced objectives also attain the same minimum. -/
theorem zero_budget_min :
    ∃ S, Critical L 0 S ∧ (∀ U, Critical L 0 U → supportGamma L S ≤ supportGamma L U) ∧
      IsLeast (Set.range (gammaObj L M)) (supportGamma L S) ∧
      IsLeast {r | ∃ σ : ℕ × ℕ → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧
        ∃ s : ℕ → ℝ, (∀ c, s c = 2 ∨ s c = 0 ∨ s c = -2) ∧
        ∃ w, phiObj L M σ s w = r} (supportGamma L S) := by
  obtain ⟨S, hs, hm, ht⟩ := enumeration_min L 0 (Nat.zero_le _)
  have hp (σ) (hσ : ∀ i, σ i = (1 : ℝ) ∨ σ i = -1) (s) (h : ∀ c, s c = (2 : ℝ) ∨ s c = 0 ∨ s c = -2)
      (w) : supportGamma L S ≤ phiObj L M σ s w :=
    ht.2 ⟨∅, empty_subset _, ∅, empty_subset _, rfl, σ, hσ, s, h, w, reduced_empty L σ s w⟩
  have hg (w) : supportGamma L S ≤ gammaObj L M w := by
    obtain ⟨σ, hσ, s, h, he⟩ := lemmaB2_le L w
    exact (hp σ hσ s h w).trans he
  obtain ⟨D, -, B, -, he, σ, hσ, s, h, v, hv⟩ := ht.1
  have hd : D = ∅ := card_eq_zero.mp (by omega)
  have hb : B = ∅ := card_eq_zero.mp (by omega)
  rw [hd, hb, reduced_empty] at hv
  obtain ⟨w, hw⟩ := lemmaB2_ge L σ hσ s h v
  refine ⟨S, hs, hm, ⟨⟨w, le_antisymm (hw.trans hv.le) (hg w)⟩, ?_⟩,
    ⟨σ, hσ, s, h, v, hv⟩, ?_⟩
  · rintro _ ⟨u, rfl⟩; exact hg u
  · rintro _ ⟨σ', hσ', s', h', u, rfl⟩; exact hp σ' hσ' s' h' u

/-- Exhaustive test, including supports smaller than the cutoff. -/
theorem enumeration_iff (hE : E ≤ 4 * M) :
    (∀ S : Finset (Fin N), S.card ≤ 12 * M + 1 + E → TPsdOn L S) ↔
      ∀ r ∈ trials L E, 1 / 80 ≤ r := by
  constructor
  · intro h r hr
    obtain ⟨S, hs, he⟩ := trial_to_support L E r hr
    exact ((psd_iff_gamma L S hs.1).mp (h S hs.2.1.le)).trans he
  intro h S hk
  by_cases h0 : (0 : Fin N) ∈ S
  · obtain ⟨U, hsu, -, hu⟩ := exists_subsuperset_card_eq (subset_univ S) hk
      (by simp; omega)
    have hu0 := hsu h0
    apply lemmaB1c_psd L S U hsu
    by_cases hc : Critical L E U
    · obtain ⟨r, hr, he⟩ := support_to_trial L E hE U hc
      exact (psd_iff_gamma L U hu0).mpr ((h r hr).trans he)
    · apply (lemmaB1b L U hu0).mpr
      unfold Critical at hc
      simp only [hu0, hu, true_and] at hc
      push Not at hc
      obtain ⟨j,hj,h1,h2⟩ := hc
      exact le_trans (by norm_num) (lemmaB1d L U hu0 j hj h1 h2)
  · exact lemmaB1a L S h0

theorem floor_budget (m : ℕ) :
    (12 * m + 1) / 256 ≤ 4 * m ∧ ((12 * m + 1) / 256 = 0 ↔ m ≤ 21) ∧
      (m = 22 → (12 * m + 1) / 256 = 1) := by omega

end FactorWidthTwoPptChannelCompositions.Gap
