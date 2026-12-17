module

public import UnitDistance.BinaryTower.TransportSign
public import UnitDistance.BinaryTower.TransportQuadratic

@[expose] public section

/-! Compatibility of integral embeddings and inertia actions in
the finite towers used to test the square-root characters. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section


open UnitDistance.MixedTower.Local
open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField
open scoped ValuativeRel
open Finset
open ValuationTheory.DiscreteValuationField

open LocalFieldTheory.DiscreteValuationField.ValuedExtension
open ValuationTheory.DiscreteValuationField.ValuedExtension
open IsLocalRing

section
variable {K L M : Type} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (B : CompleteDVF.{0,0} K) (T : CompleteDVF.{0,0} L) (W : CompleteDVF.{0,0} M)

theorem extend_trans [B.valuation.HasExtension T.valuation]
    [T.valuation.HasExtension W.valuation] : B.valuation.HasExtension W.valuation := by
  refine ⟨?_⟩
  rw [Valuation.isEquiv_iff_val_le_one]
  intro y
  change B.valuation y ≤ 1 ↔ W.valuation (algebraMap K M y) ≤ 1
  rw [IsScalarTower.algebraMap_apply K L M,
    Valuation.HasExtension.val_map_le_one_iff T.valuation W.valuation,
    Valuation.HasExtension.val_map_le_one_iff B.valuation T.valuation]

theorem extend_right [B.valuation.HasExtension T.valuation]
    [B.valuation.HasExtension W.valuation] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] : T.valuation.HasExtension W.valuation := by
  let v := W.valuation.comap (algebraMap L M)
  let : B.valuation.HasExtension v := by
    refine ⟨?_⟩
    rw [Valuation.isEquiv_iff_val_le_one]
    intro y
    change B.valuation y ≤ 1 ↔ W.valuation (algebraMap L M (algebraMap K L y)) ≤ 1
    rw [← IsScalarTower.algebraMap_apply K L M,
      Valuation.HasExtension.val_map_le_one_iff B.valuation W.valuation]
  exact ⟨hasUniqueValuationExtension_of_finite_separable B T v⟩

theorem integer_local [B.valuation.HasExtension T.valuation] :
    IsLocalHom (algebraMap B.valuationSubring T.valuationSubring) := by
  apply ((IsLocalRing.local_hom_TFAE
    (algebraMap B.valuationSubring T.valuationSubring)).out 5 1).mp
  ext x
  rw [Ideal.mem_comap]
  change algebraMap B.valuationSubring T.valuationSubring x ∈ T.maximalIdeal ↔
    x ∈ B.maximalIdeal
  rw [T.mem_maximalIdeal_iff,B.mem_maximalIdeal_iff]
  exact Valuation.HasExtension.val_map_lt_one_iff B.valuation T.valuation (x:K)

end

section
variable (K E : Type) [Field K] [Field E] [Algebra K E]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FiniteDimensional K E] [IsGalois K E]

theorem inertia_residue {σ : Gal(E/K)} (hσ : σ ∈ localUpperRamificationGroup K E 0)
    (a : (chosenLocalExtensionCompleteDVF K E).valuationSubring) :
    residue _ (valuationSubringAutOfUniqueExtension
      (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K E) σ a) =
    residue _ a := by
  rw [local_upper_zero] at hσ
  change σ ∈ lowerRamificationGroup
    (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K E) 0 at hσ
  rw [← Nat.cast_zero (R:=ℝ)] at hσ
  rw [mem_lowerRamificationGroup_nat_iff] at hσ
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff]
  simpa only [Nat.zero_add,pow_one] using hσ a

end

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
