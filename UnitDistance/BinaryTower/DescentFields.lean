module

public import UnitDistance.BinaryTower.UpperCompare
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-! Descent across an extension whose upper group at an index above
the cutoff is still the full group. The descended quotient need not
use the same defining polynomial. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open UnitDistance.MixedTower.Local
open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField
open scoped ValuativeRel
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1320000
noncomputable section

variable {P : Type} [Group P]

def Realized (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (P : Type) [Group P] (z : ℝ) : Prop :=
  ∃ M : Type, ∃ _field : Field M, ∃ _alg : Algebra K M, ∃ _fin : FiniteDimensional K M,
    ∃ _gal : IsGalois K M, ∃ f : Gal(M/K) →* P, Function.Surjective f ∧
      ∀ t : ℝ, z < t → ∀ σ ∈ localUpperRamificationGroup K M t, f σ = 1

variable (K L E : Type) [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [FiniteDimensional K L] [FiniteDimensional K E] [FiniteDimensional L E]
    [IsGalois K L] [IsGalois K E] [IsGalois L E]

local notation "hK" => chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K E
local notation "hL" => chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension L E
local notation "U₁" => localUpperRamificationGroup K E
local notation "U₂" => localUpperRamificationGroup L E
local notation "D₁" => localLowerRamificationGroup K E
local notation "D₂" => localLowerRamificationGroup L E

variable {z s : ℝ}

theorem project_over (hz : 0 ≤ z) (hs : z < s) (hfull : localUpperRamificationGroup K L s = ⊤)
    (f : Gal(E/L) →* P) (hf : Function.Surjective f)
    (hk : ∀ t : ℝ, z < t → ∀ σ ∈ U₂ t, f σ = 1) : Realized K P z := by
  let : (U₁ s).Normal := lowerRamificationGroup_normal hK _
  have ht : (U₁ s).map (res K L E) = ⊤ := by rw [upper_restrict,hfull]
  have hu (t : ℝ) (h : z < t) (a : Gal(E/L)) (ha : inc K L E a ∈ U₁ t) : f a = 1 :=
    hk t h a (inc_upper K L E (hz.trans h.le) ha)
  obtain ⟨F,hF,hd⟩ := extend_projection (inc K L E) (res K L E) f (restrict_range K L E)
    (U₁ s) ht (hu s hs)
  refine ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,F,?_,?_⟩
  · intro a
    obtain ⟨x,hx⟩ := hf a
    exact ⟨inc K L E x,(hF x).trans hx⟩
  intro t h
  apply hd (U₁ t) _ (hu t h)
  have hanti : Antitone U₁ := (lowerRamificationGroup_antitone hK).comp_monotone
    (inverseHerbrandFunctionOfUniqueExtension_strictMono hK).monotone
  exact (le_total s t).imp (fun h => hanti h) (fun h => hanti h)

theorem descend [CharZero K] (hz : 0 ≤ z) (hs : z < s)
    (hfull : localUpperRamificationGroup K L s = ⊤) (h : Realized L P z) : Realized K P z := by
  obtain ⟨M,hM,ha,hf,hg,f,hSur,hk⟩ := h
  let : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  let : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : FiniteDimensional K M := FiniteDimensional.trans K L M
  let i : M →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let : Algebra M (AlgebraicClosure K) := i.toRingHom.toAlgebra
  let : IsScalarTower K M (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq (fun a => (i.commutes a).symm)
  let N := IntermediateField.normalClosure K M (AlgebraicClosure K)
  let : Algebra L N := ((algebraMap M N).comp (algebraMap L M)).toAlgebra
  let : IsScalarTower L M N := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower K L N := IsScalarTower.of_algebraMap_eq (fun a =>
    IsScalarTower.algebraMap_apply K M N a)
  let : FiniteDimensional L N := FiniteDimensional.right K L N
  let : IsGalois K N := IsGalois.mk
  let : IsGalois L N := IsGalois.tower_top_of_isGalois K L N
  apply project_over K L N hz hs hfull (f.comp (res L M N))
    (hSur.comp (AlgEquiv.restrictNormalHom_surjective N))
  intro t ht σ hσ
  apply hk t ht
  rw [← upper_restrict L M N t]
  exact ⟨σ,hσ,rfl⟩

end
end UnitDistance.BinaryTower.Ramification.Compare
