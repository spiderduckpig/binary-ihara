module

public import UnitDistance.MixedTower.Local.Herbrand
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.Ramification.LocalField.BaseChange
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.PrincipalUnitQuotients

@[expose] public section

/-!
# Local upper bounds and transport to a conjugate prime
-/

noncomputable section

namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel Topology
open LocalFieldTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher

variable (K E : Type) [Field K] [Field E] [Algebra K E] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FiniteDimensional K E] [IsGalois K E]

abbrev LocalBounds (Q : Bool) :=
  Bounds (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K E) Q

theorem local_upper_zero :
    localUpperRamificationGroup K E 0 = localLowerRamificationGroup K E 0 := by
  exact congrArg (lowerRamificationGroup
    (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K E))
    (psi_zero (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K E))

variable {K E} {L F : Type} [Field L] [Field F] [Algebra L F] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [FiniteDimensional L F] [IsGalois L F] {Q : Bool}

theorem LocalBounds.transfer (b : LocalBounds K E Q)
    (f : Gal(E/K) ≃* Gal(F/L))
    (h : ∀ r, (localUpperRamificationGroup K E r).map f.toMonoidHom =
      localUpperRamificationGroup L F r) : LocalBounds L F Q := by
  have e (r : ℝ) : Nat.card (localUpperRamificationGroup L F r) =
      Nat.card (localUpperRamificationGroup K E r) := by
    rw [← h, Subgroup.card_map_of_injective f.injective]
  refine ⟨?_,fun r hr => (e r).le.trans (b.after_one _ hr),
    fun hq r hr => (e r).le.trans (b.after_half hq _ hr),
    fun r hr => (e r).le.trans (b.after_two _ hr),
    fun r hr => (e r).le.trans (b.after_three _ hr),?_⟩
  · have h0 := e 0
    rw [local_upper_zero, local_upper_zero] at h0
    exact h0.trans b.inertia
  · intro r hr
    have hr' : localUpperRamificationGroup K E r = ⊥ := b.after_four r hr
    change localUpperRamificationGroup L F r = ⊥
    rw [← h, hr', Subgroup.map_bot]

theorem LocalBounds.congr {M : Type} [Field M] [Algebra K M] [FiniteDimensional K M]
    [IsGalois K M] (b : LocalBounds K E Q) (e : E ≃ₐ[K] M) : LocalBounds K M Q :=
  b.transfer (AlgEquiv.autCongr e) (localUpperRamificationGroup_map_autCongr K E M e)

theorem LocalBounds.transport (b : LocalBounds K E Q)
    (σ : K ≃+* L) (τ : E ≃+* F)
    (he : ∀ x, τ (algebraMap K E x) = algebraMap L F (σ x))
    (hv : ∀ x, ValuativeRel.valuation K x ≤ 1 ↔ ValuativeRel.valuation L (σ x) ≤ 1) :
    LocalBounds L F Q := by
  let : Algebra K F := ((algebraMap L F).comp σ.toRingHom).toAlgebra
  let e : E ≃ₐ[K] F := { τ with commutes' := he }
  let : FiniteDimensional K F := Module.Finite.equiv e.toLinearEquiv
  let : IsGalois K F := IsGalois.of_algEquiv e
  exact (b.congr e).transfer (galoisGroupEquivOfBaseRingEquiv K L F σ (fun _ => rfl))
    (localUpperRamificationGroup_map_baseRingEquiv K L F σ (fun _ => rfl) hv)

open Filter

theorem valuation_lt_one_of_continuous (σ : K ≃+* L) (hc : Continuous σ)
    {x : K} (h : ValuativeRel.valuation K x < 1) :
    ValuativeRel.valuation L (σ x) < 1 := by
  let a : 𝒪[K] := ⟨x,h.le⟩
  have hm : a ∈ (𝓂[K] : Ideal 𝒪[K]) := by
    change ¬ IsUnit a
    rintro ⟨u,hu⟩
    have he : x * ((↑(u⁻¹) : 𝒪[K]) : K) = 1 := by
      exact congrArg Subtype.val ((congrArg (· * (↑(u⁻¹) : 𝒪[K])) hu.symm).trans (u.val_inv))
    have hl : ValuativeRel.valuation K (((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) : K) ≤ 1 := (↑(u⁻¹) : 𝒪[K]).property
    have hn := congrArg (ValuativeRel.valuation K) he
    rw [map_mul, map_one] at hn
    exact h.ne (le_antisymm h.le (hn.symm.le.trans (mul_le_of_le_one_right zero_le hl)))
  have ht : Tendsto (fun n : ℕ => σ (x^(n+1))) atTop (𝓝 0) := by
    have he := (hc.comp (continuous_subtype_val : Continuous (fun a : 𝒪[K] => (a:K)))).continuousAt
      (x := 0)
    have hh := he.tendsto.comp (tendsto_pow_succ_of_mem_maximalIdeal K hm)
    change Tendsto (fun n : ℕ => σ (x^(n+1))) atTop (𝓝 (σ 0)) at hh
    rwa [map_zero] at hh
  have hn : {x : L | ValuativeRel.valuation L x < 1} ∈ 𝓝 0 :=
    (IsValuativeTopology.mem_nhds_zero_iff _).mpr ⟨1, Set.Subset.rfl⟩
  obtain ⟨n,hn⟩ := (ht.eventually hn).exists
  change ValuativeRel.valuation L (σ (x^(n+1))) < 1 at hn
  rw [map_pow, map_pow] at hn
  exact lt_of_not_ge fun h' => hn.not_ge (one_le_pow₀ h')

theorem valuation_le_one_iff_of_continuous (σ : K ≃+* L) (hc : Continuous σ)
    (hs : Continuous σ.symm) (x : K) :
    ValuativeRel.valuation K x ≤ 1 ↔ ValuativeRel.valuation L (σ x) ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  have hv : ValuativeRel.valuation K x⁻¹ < 1 ↔ ValuativeRel.valuation L (σ x)⁻¹ < 1 := by
    rw [← map_inv₀]
    exact ⟨valuation_lt_one_of_continuous σ hc,fun h =>
      by simpa using valuation_lt_one_of_continuous σ.symm hs h⟩
  rw [map_inv₀, map_inv₀, inv_lt_one₀ ((ValuativeRel.valuation K).pos_iff.mpr h),
    inv_lt_one₀ ((ValuativeRel.valuation L).pos_iff.mpr (by simpa using h))] at hv
  exact le_iff_le_iff_lt_iff_lt.mpr hv

end UnitDistance.MixedTower.Local

