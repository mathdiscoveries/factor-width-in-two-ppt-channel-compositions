/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Seed.Data
public import FactorWidthTwoPptChannelCompositions.Boundary.Forms

/-! # The boundary matrix `Q` and its supporting functional

Lemma 2.8 of the written proof: from the data of a `PreSeed`, the least `α ≥ 0` with
`V_δ + α I ∈ 𝒦` is positive, and a supporting functional `W` of `𝒦` at the boundary matrix
`Q = V_δ + α I`, with `Tr(W Q) = 0` (W2), and a coordinate `p` satisfy (W1)–(W4). The
algebraicity of `α` is not needed here. On the way, admissibility passes to subsets, and every
subset of a pair `{u, v}` is admissible when `h u v + h v u ≤ 0`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions

open Matrix Filter Topology

namespace Boundary

/-- Section 2.7 of the written proof, the remark after the definition of admissible sets. -/
theorem admissible_subset {m : ℕ} {h : Fin m → Fin m → ℤ} {S : Set (Fin m)}
    (hS : Admissible h S) {T : Set (Fin m)} (hT : T ⊆ S) : Admissible h T := by
  obtain ⟨q, hq⟩ := hS
  exact ⟨q, fun u hu v hv huv => hq u (hT hu) v (hT hv) huv⟩

/-- Section 2.7 of the written proof, the remark after the definition of admissible sets that
uses Lemma 2.6(b). -/
theorem admissible_of_subset_pair {m : ℕ} {h : Fin m → Fin m → ℤ}
    (hsum : ∀ u v, h u v + h v u ≤ 0) (u v : Fin m) {T : Set (Fin m)} (hT : T ⊆ {u, v}) :
    Admissible h T := by
  refine ⟨fun w => if w = u then h u v else 0, fun x hx y hy hxy => ?_⟩
  have hx' := hT hx
  have hy' := hT hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx' hy'
  rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy' <;> rw [hx', hy'] at hxy ⊢
  · exact absurd rfl hxy
  · simp [Ne.symm hxy]
  · simp only [hxy, ↓reduceIte]
    linarith [hsum u v]
  · exact absurd rfl hxy

end Boundary

/-- Lemma 2.8 of the written proof: for every `PreSeed` there is a `Seed` of the same order. The
proof builds it from the exponents, the table, `E` and `δ` of the `PreSeed`, but the statement
records only the order. -/
theorem exists_seed_of_preSeed (P : PreSeed) :
    ∃ S : Seed, S.m = P.m := by
  obtain ⟨m, three_le, a, a_abs, a_anti, E, E_symm, E_posDef, a_eq_zero, h, h_le, h_attained,
    δ, δ_pos, δ_lt_one, H, H_symm, H_nonneg, H_neg⟩ := P
  have hEdiag : ∀ v, E v v ≠ 0 := fun v => by
    have := E_posDef.diag_pos (i := v)
    simp only [map_apply] at this
    exact_mod_cast this.ne'
  have hsum : ∀ u v, h u v + h v u ≤ 0 := fun u v => by
    have h1 := h_le u v v (hEdiag v)
    have h2 := h_le v u u (hEdiag u)
    have h3 := a_anti u v
    linarith
  set 𝒮 : Set (Set (Fin m)) := {S | Admissible h S} with h𝒮def
  have h𝒮 : ∀ S ∈ 𝒮, ∀ T ⊆ S, T ∈ 𝒮 := fun S hS T hT => Boundary.admissible_subset hS hT
  have hpair : ∀ u v : Fin m, ∀ T ⊆ ({u, v} : Set (Fin m)), T ∈ 𝒮 :=
    fun u v T hT => Boundary.admissible_of_subset_pair hsum u v hT
  set V := seedV E δ with hVdef
  have hVs : Vᵀ = V := by
    ext u v
    by_cases huv : u = v
    · subst huv; rfl
    · simp [hVdef, seedV, huv, Ne.symm huv, E_symm u v]
  have hVK : V ∉ supportCone 𝒮 := fun hV =>
    (Boundary.trace_nonneg_of_mem H_nonneg hV).not_gt H_neg
  have hI := Boundary.one_mem_supportCone hpair
  set A : Set ℝ := {c | 0 ≤ c ∧ V + c • (1 : Matrix (Fin m) (Fin m) ℝ) ∈ supportCone 𝒮}
    with hAdef
  have hAc : IsClosed A :=
    isClosed_Ici.inter ((isClosed_supportCone 𝒮 h𝒮).preimage (by fun_prop))
  have hAne : A.Nonempty := Boundary.exists_add_smul_one_mem h𝒮 hpair V hVs
  have hAbdd : BddBelow A := ⟨0, fun c hc => hc.1⟩
  set α := sInf A with hαdef
  have hαA : α ∈ A := hAc.csInf_mem hAne hAbdd
  have hαpos : 0 < α := by
    rcases hαA.1.eq_or_lt with h0 | h0
    · exfalso
      apply hVK
      have := hαA.2
      rwa [← h0, zero_smul, add_zero] at this
    · exact h0
  have hmin : ∀ c ∈ A, α ≤ c := fun c hc => csInf_le hAbdd hc
  set X : ℕ → Matrix (Fin m) (Fin m) ℝ := fun n => V + (α - 1 / ((n : ℝ) + 1)) • 1 with hXdef
  have hX : Tendsto X atTop (𝓝 (V + α • 1)) := by
    have := (((tendsto_const_nhds (x := α)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).smul_const
      (1 : Matrix (Fin m) (Fin m) ℝ)).const_add V
    rw [hXdef]
    simpa using this
  have hXs : ∀ n, (X n)ᵀ = X n := fun n => by
    simp [hXdef, transpose_add, transpose_smul, hVs]
  have hout : ∀ n, X n ∉ supportCone 𝒮 := by
    intro n hn
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_cases hc : 0 ≤ α - 1 / ((n : ℝ) + 1)
    · have := hmin _ ⟨hc, hn⟩
      linarith
    · apply hVK
      have := Boundary.add_mem_supportCone hn
        (Boundary.smul_mem_supportCone hI (c := 1 / ((n : ℝ) + 1) - α) (by linarith))
      convert this using 1
      rw [hXdef, add_assoc, ← add_smul]
      simp
  obtain ⟨W₀, hW₀s, hW₀ne, hW₀K, hW₀Q⟩ := Boundary.exists_limit_functional h𝒮 X _ hX hXs hout
  have hW₀Q' : (W₀ * (V + α • 1)).trace = 0 := le_antisymm hW₀Q (hW₀K _ hαA.2)
  obtain ⟨p, hp⟩ : ∃ p, 0 < W₀ p p := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    exact hW₀ne (Boundary.eq_zero_of_trace hpair hW₀s hW₀K fun u =>
      le_antisymm (hcon u) (Boundary.diag_nonneg_of_trace hpair hW₀K u))
  set W := (W₀ p p)⁻¹ • W₀ with hWdef
  have hWs : Wᵀ = W := by simp [hWdef, transpose_smul, hW₀s]
  have hWtr : ∀ Z, (W * Z).trace = (W₀ p p)⁻¹ * (W₀ * Z).trace := fun Z => by
    rw [hWdef, Matrix.smul_mul, trace_smul, smul_eq_mul]
  have hWK : ∀ Z ∈ supportCone 𝒮, 0 ≤ (W * Z).trace := fun Z hZ => by
    rw [hWtr]
    exact mul_nonneg (inv_nonneg.2 hp.le) (hW₀K Z hZ)
  have hWpp : W p p = 1 := by simp [hWdef, hp.ne']
  refine ⟨
    { m := m, three_le := three_le, a := a, a_abs := a_abs, a_anti := a_anti, E := E,
      E_symm := E_symm, E_posDef := E_posDef, a_eq_zero := a_eq_zero, h := h, h_le := h_le,
      h_attained := h_attained, δ := δ, δ_pos := δ_pos, δ_lt_one := δ_lt_one, α := α,
      α_pos := hαpos, Q_mem := hαA.2, p := p, W := W, W_symm := ?_, W1 := ?_, W2 := ?_,
      W3 := ?_, W4 := ?_ }, rfl⟩
  · intro u v
    rw [← transpose_apply W u v, hWs]
  · exact fun z hz => Boundary.re_quad_nonneg h𝒮 hWK hz
  · rw [hWtr, hW₀Q', mul_zero]
  · exact ⟨hWpp, Boundary.diag_nonneg_of_trace hpair hWK⟩
  · exact fun z hz => Boundary.norm_sq_mulVec_apply_le h𝒮 hWs hWK hWpp hz

end FactorWidthTwoPptChannelCompositions
