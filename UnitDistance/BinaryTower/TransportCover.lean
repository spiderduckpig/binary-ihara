module

public import UnitDistance.BinaryTower.TransportMarked

@[expose] public section

/-! Use a finite Galois overfield over the original unramified
base for the comparison field and all the marked square roots. -/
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

open IntermediateField

variable (F N D : Type) [Field F] [Field N] [Field D]
    [Algebra F N] [Algebra F D] [FiniteDimensional F N] [FiniteDimensional F D] [CharZero F]

theorem common_cover :
    ∃ M : Type, ∃ _f : Field M, ∃ _a : Algebra F M, ∃ _d : FiniteDimensional F M,
      ∃ _g : IsGalois F M, Nonempty (N →ₐ[F] M) ∧ Nonempty (D →ₐ[F] M) := by
  let M := normalClosure F N (AlgebraicClosure F) ⊔ normalClosure F D (AlgebraicClosure F)
  let i : N →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let j : D →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  refine ⟨M,inferInstance,inferInstance,inferInstance,IsGalois.mk,⟨i.codRestrict M.toSubalgebra ?_⟩,
    ⟨j.codRestrict M.toSubalgebra ?_⟩⟩
  · intro x
    exact (show i.fieldRange ≤ M from i.fieldRange_le_normalClosure.trans le_sup_left) ⟨x,rfl⟩
  · intro x
    exact (show j.fieldRange ≤ M from j.fieldRange_le_normalClosure.trans le_sup_right) ⟨x,rfl⟩

section
variable (K M : Type) [Field K] [Field M] [Algebra F K] [Algebra K M] [Algebra F M]
    [IsScalarTower F K M] [Algebra D M] [IsScalarTower F D M]
    [FiniteDimensional F K] [FiniteDimensional F M] [FiniteDimensional K M]
    [IsGalois F M] [IsGalois K M] [IsGalois F D]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation K)]

theorem fixed_above (h0 : localUpperRamificationGroup F D 0 = ⊥)
    {σ : Gal(M/K)} (hσ : σ ∈ localUpperRamificationGroup K M 0)
    (x : D) : σ (algebraMap D M x) = algebraMap D M x := by
  have hs : inc F K M σ ∈ localUpperRamificationGroup F M 0 := by
    rw [local_upper_zero,lower_inc,← local_upper_zero]
    exact hσ
  have he : res F D M (inc F K M σ) ∈ localUpperRamificationGroup F D 0 := by
    rw [← upper_restrict F D M]
    exact ⟨_,hs,rfl⟩
  rw [h0,Subgroup.mem_bot] at he
  have hr := (inc F K M σ).restrictNormal_commutes D x
  change algebraMap D M (res F D M (inc F K M σ) x) = σ (algebraMap D M x) at hr
  rw [he] at hr
  exact hr.symm

end

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
