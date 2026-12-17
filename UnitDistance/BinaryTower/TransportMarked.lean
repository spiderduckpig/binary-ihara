module

public import UnitDistance.BinaryTower.TransportFiltration

@[expose] public section

/-! Descent with marked elements in an auxiliary extension.
An element is tested only when it is fixed at upper level two.
This bound stays unchanged through each totally ramified root step. -/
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


variable {B D P X : Type} [Field B] [Field D] [Algebra B D] [Group P]

/-- The base B and the auxiliary field D are fixed through every step.
All the signs are read using the same embedding of D. -/
def Marked (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (B' : Type) [Field B'] [Algebra B' K] [Algebra B' D]
    (r : X → D) (R : X → P → Prop) (z : ℝ) : Prop :=
  ∃ M : Type, ∃ _field : Field M, ∃ _alg : Algebra K M, ∃ _fin : FiniteDimensional K M,
    ∃ _gal : IsGalois K M, ∃ i : D →+* M,
      (∀ b, i (algebraMap B' D b) = algebraMap K M (algebraMap B' K b)) ∧
      ∃ f : Gal(M/K) →* P, Function.Surjective f ∧
        (∀ t : ℝ, z < t → ∀ σ ∈ localUpperRamificationGroup K M t, f σ = 1) ∧
        ∀ x : X, (∀ σ ∈ localUpperRamificationGroup K M 2, σ (i (r x)) = i (r x)) →
          ∀ σ ∈ localUpperRamificationGroup K M 0, σ (i (r x)) = i (r x) ↔ R x (f σ)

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


variable [Algebra B K] [Algebra B L] [IsScalarTower B K L]
    {r : X → D} {R : X → P → Prop} {z : ℝ}

theorem project_marked (hz : 0 ≤ z) (hs : z < 2) (hfull : localUpperRamificationGroup K L 2 = ⊤)
    (i : D →+* E) (hi : ∀ b, i (algebraMap B D b) = algebraMap L E (algebraMap B L b))
    (f : Gal(E/L) →* P) (hf : Function.Surjective f)
    (hk : ∀ t : ℝ, z < t → ∀ σ ∈ U₂ t, f σ = 1)
    (hr : ∀ x : X, (∀ σ ∈ U₂ 2, σ (i (r x)) = i (r x)) →
      ∀ σ ∈ U₂ 0, σ (i (r x)) = i (r x) ↔ R x (f σ)) :
    Marked K B r R z := by
  let : (U₁ 2).Normal := lowerRamificationGroup_normal hK _
  have ht : (U₁ 2).map (res K L E) = ⊤ := by rw [upper_restrict,hfull]
  have hu (t : ℝ) (h : z < t) (a : Gal(E/L)) (ha : inc K L E a ∈ U₁ t) : f a = 1 :=
    hk t h a (inc_upper K L E (hz.trans h.le) ha)
  obtain ⟨F,hF,hd⟩ := extend_projection (inc K L E) (res K L E) f (restrict_range K L E)
    (U₁ 2) ht (hu 2 hs)
  have hb : ∀ t : ℝ, z < t → ∀ σ ∈ U₁ t, F σ = 1 := by
    intro t h
    apply hd (U₁ t) _ (hu t h)
    have hanti : Antitone U₁ := (lowerRamificationGroup_antitone hK).comp_monotone
      (inverseHerbrandFunctionOfUniqueExtension_strictMono hK).monotone
    exact (le_total 2 t).imp (fun h => hanti h) (fun h => hanti h)
  refine ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,i,?_,F,?_,hb,?_⟩
  · intro b
    rw [hi,IsScalarTower.algebraMap_apply B K L,← IsScalarTower.algebraMap_apply K L E]
  · intro a
    obtain ⟨x,hx⟩ := hf a
    exact ⟨inc K L E x,(hF x).trans hx⟩
  intro x hx σ hσ
  obtain ⟨y,hy,v,hv,rfl⟩ := correct K L E (by norm_num) hfull σ hσ
  rw [map_mul,hF,hb 2 hs v hv,mul_one,AlgEquiv.mul_apply,hx v hv]
  exact hr x (fun g hg => hx _ ((upper_full K L E (by norm_num) hfull g).mpr hg)) y hy

theorem descend_marked [CharZero K] (hz : 0 ≤ z) (hs : z < 2)
    (hfull : localUpperRamificationGroup K L 2 = ⊤) (h : Marked L B r R z) :
    Marked K B r R z := by
  obtain ⟨M,hM,ha,hf,hg,j,hj,f,hSur,hk,hr⟩ := h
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
  refine project_marked K L N hz hs hfull ((algebraMap M N).comp j)
    (fun b => by rw [RingHom.comp_apply,hj]; rfl) (f.comp (res L M N))
    (hSur.comp (AlgEquiv.restrictNormalHom_surjective N)) ?_ ?_
  · intro t ht σ hσ
    apply hk t ht
    rw [← upper_restrict L M N t]
    exact ⟨σ,hσ,rfl⟩
  intro x hx σ hσ
  have he (g : Gal(N/L)) :
      g (((algebraMap M N).comp j) (r x)) = ((algebraMap M N).comp j) (r x) ↔
      res L M N g (j (r x)) = j (r x) := by
    rw [RingHom.comp_apply,← g.restrictNormal_commutes M]
    exact (algebraMap M N).injective.eq_iff
  rw [he]
  apply hr x
  · intro τ hτ
    rw [← upper_restrict L M N 2] at hτ
    obtain ⟨g,hg,rfl⟩ := hτ
    exact (he g).mp (hx g hg)
  · rw [← upper_restrict L M N 0]
    exact ⟨σ,hσ,rfl⟩

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
