module

public import UnitDistance.MixedTower.Local.Conjugation
public import UnitDistance.MixedTower.Local.Bounds

@[expose] public section

/-!
# Upper ramification in arbitrary finite Galois towers
-/

noncomputable section
namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel
open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher

variable (K L E : Type) [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [FiniteDimensional K E] [IsGalois K L] [IsGalois K E]

/-- The upper groups commute with restriction in arbitrary towers. -/
theorem upper_restrict (t : ℝ) :
    (localUpperRamificationGroup K E t).map (res K L E) =
      localUpperRamificationGroup K L t := by
  let i : E →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let j := i.comp (IsScalarTower.toAlgHom K L E)
  let A := j.fieldRange
  let B := i.fieldRange
  let a : L ≃ₐ[K] A := j.equivFieldRange
  let b : E ≃ₐ[K] B := i.equivFieldRange
  let : FiniteDimensional K A := Module.Finite.equiv a.toLinearEquiv
  let : FiniteDimensional K B := Module.Finite.equiv b.toLinearEquiv
  let : IsGalois K A := IsGalois.of_algEquiv a
  let : IsGalois K B := IsGalois.of_algEquiv b
  have hab : A ≤ B := by
    rintro _ ⟨x,rfl⟩
    exact ⟨algebraMap L E x,rfl⟩
  let ρ := intermediateFieldRestrictNormalHom A B hab
  have he : (AlgEquiv.autCongr a).toMonoidHom.comp (res K L E) =
      ρ.comp (AlgEquiv.autCongr b).toMonoidHom := by
    apply MonoidHom.ext
    intro g
    apply AlgEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := a.surjective y
    apply A.val.injective
    change A.val (a ((res K L E g) (a.symm (a x)))) =
      A.val (ρ (AlgEquiv.autCongr b g) (a x))
    rw [a.symm_apply_apply, intermediateFieldRestrictNormalHom_apply_val]
    change j (g.restrictNormal L x) =
      B.val (b (g (b.symm (b (algebraMap L E x)))))
    rw [b.symm_apply_apply]
    exact congrArg i (g.restrictNormal_commutes L x)
  apply (Subgroup.map_injective (f := (AlgEquiv.autCongr a).toMonoidHom)
    (AlgEquiv.autCongr a).injective)
  rw [Subgroup.map_map, he, ← Subgroup.map_map,
    localUpperRamificationGroup_map_autCongr, localUpperRamificationGroup_map_autCongr]
  exact localUpperRamificationGroup_map_restrict K A B hab t

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [FiniteDimensional L E] [IsGalois L E]

omit [FiniteDimensional K L] [IsGalois K L] in
theorem lower_inc (x : Gal(E/L)) (t : ℝ) :
    inc K L E x ∈ localLowerRamificationGroup K E t ↔
      x ∈ localLowerRamificationGroup L E t := by
  let A := localCompleteDVF K
  let B := localCompleteDVF L
  let C := chosenLocalExtensionCompleteDVF L E
  let C' := chosenLocalExtensionCompleteDVF K E
  let : A.valuation.HasExtension B.valuation := by
    change (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation L)
    infer_instance
  let : B.valuation.HasExtension C.valuation := chosenLocalExtensionCompleteDVF_hasExtension L E
  let : A.valuation.HasExtension C.valuation := by
    refine ⟨?_⟩
    rw [Valuation.isEquiv_iff_val_le_one]
    intro y
    change A.valuation y ≤ 1 ↔ C.valuation (algebraMap K E y) ≤ 1
    rw [IsScalarTower.algebraMap_apply K L E,
      Valuation.HasExtension.val_map_le_one_iff B.valuation C.valuation,
      Valuation.HasExtension.val_map_le_one_iff A.valuation B.valuation]
  have hv : C'.valuation.IsEquiv C.valuation :=
    chosenLocalExtensionCompleteDVF_hasUniqueValuationExtension K E C.valuation
  have hu : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      A.toDVF C.toDVF := by
    intro Γ _ w hw
    exact hv.symm.trans (chosenLocalExtensionCompleteDVF_hasUniqueValuationExtension K E w)
  have he : localLowerRamificationGroup K E t = lowerRamificationGroup hu t :=
    lowerRamificationGroup_eq_of_valuationSubring_eq
      (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K E) hu
      ((Valuation.isEquiv_iff_valuationSubring _ _).mp hv) t
  rw [he]
  exact Iff.rfl

variable (hu : localUpperRamificationGroup K L 0 = ⊥)
include hu

local notation "hK" => chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K E
local notation "hL" => chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension L E

theorem lower_unramified {t : ℝ} (ht : 0 ≤ t) :
    (localLowerRamificationGroup L E t).map (inc K L E) =
      localLowerRamificationGroup K E t := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (lower_inc K L E x t).mpr hx
  · intro g hg
    have h0 : g ∈ localUpperRamificationGroup K E 0 := by
      rw [local_upper_zero]
      exact lowerRamificationGroup_antitone hK ht hg
    have hr : res K L E g ∈ (localUpperRamificationGroup K E 0).map (res K L E) :=
      ⟨g,h0,rfl⟩
    rw [upper_restrict,hu,Subgroup.mem_bot] at hr
    obtain ⟨x,rfl⟩ := inc_lift K L E hr
    exact ⟨x,(lower_inc K L E x t).mp hg,rfl⟩

theorem herbrand_unramified (t : ℝ) :
    herbrandFunctionOfUniqueExtension hL t = herbrandFunctionOfUniqueExtension hK t := by
  apply RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction_eq_of_card_lower_eq
    (lowerRamificationFiltrationOfUniqueExtension hL)
    (lowerRamificationFiltrationOfUniqueExtension hK) _ t
  intro n
  change Nat.card (localLowerRamificationGroup L E n) = Nat.card (localLowerRamificationGroup K E n)
  rw [← lower_unramified K L E hu (Nat.cast_nonneg n),
    Subgroup.card_map_of_injective (inc_inj K L E)]

theorem psi_unramified (t : ℝ) :
    inverseHerbrandFunctionOfUniqueExtension hL t =
      inverseHerbrandFunctionOfUniqueExtension hK t := by
  apply (herbrandFunctionOfUniqueExtension_strictMono hK).injective
  rw [← herbrand_unramified K L E hu,herbrandFunctionOfUniqueExtension_psi,
    herbrandFunctionOfUniqueExtension_psi]

theorem upper_unramified {t : ℝ} (ht : 0 ≤ t) :
    (localUpperRamificationGroup L E t).map (inc K L E) =
      localUpperRamificationGroup K E t := by
  change (localLowerRamificationGroup L E (inverseHerbrandFunctionOfUniqueExtension hL t)).map
    (inc K L E) = localLowerRamificationGroup K E (inverseHerbrandFunctionOfUniqueExtension hK t)
  rw [psi_unramified K L E hu, lower_unramified K L E hu (psi_nonneg hK ht)]

theorem upper_stable {t : ℝ} (ht : 0 ≤ t) (f : Gal(E/K)) {x : Gal(E/L)}
    (hx : x ∈ localUpperRamificationGroup L E t) :
    action K L E f x ∈ localUpperRamificationGroup L E t := by
  let I := localUpperRamificationGroup K E t
  have hi : inc K L E x ∈ I := by
    unfold I
    rw [← upper_unramified K L E hu ht]
    exact ⟨x,hx,rfl⟩
  have hn : I.Normal := by
    exact lowerRamificationGroup_normal hK (inverseHerbrandFunctionOfUniqueExtension hK t)
  have h' := hn.conj_mem _ hi f
  unfold I at h'
  rw [← action_spec K L E, ← upper_unramified K L E hu ht] at h'
  obtain ⟨y,hy,e⟩ := h'
  exact (inc_inj K L E e) ▸ hy

end UnitDistance.MixedTower.Local

