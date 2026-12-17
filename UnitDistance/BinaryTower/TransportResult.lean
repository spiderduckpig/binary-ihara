module

public import UnitDistance.BinaryTower.TransportAttach
public import UnitDistance.BinaryTower.TransportHalve

@[expose] public section

/-! A marked comparison over the smaller unramified base.
The finite quotient is defined over that base. Inertia fixes the
larger constant field and reads every unit square-root action. -/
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

open IsLocalRing

variable {E B P X : Type} [Field E] [Field B] [Fintype B] [Group P]
    (T : CompleteDVF.{0,0} E)
local notation "S" => T.valuationSubring

variable (F C D : Type) [Field F] [Field C] [Field D] [Algebra F C] [Algebra C D]
    [Algebra F D] [IsScalarTower F C D]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel C] [TopologicalSpace C] [IsNonarchimedeanLocalField C]
local notation "A" => CompleteDVF.valuationSubring (localCompleteDVF C)

def MarkedUnits (r : X → D) (a : X → A) (n : ℕ)
    (c : B →+* S) (γ : P → S ≃+* S) (α : P → B) (z : ℝ) : Prop :=
  ∃ (v : B ≃+* ResidueField A) (M : Type), ∃ _field : Field M,
    ∃ _a : Algebra F M, ∃ _b : Algebra C M, ∃ _t : IsScalarTower F C M,
    ∃ _fin : FiniteDimensional F M, ∃ _gal : IsGalois F M,
    ∃ i : D →ₐ[C] M, ∃ f : Gal(M/F) →* P, Function.Surjective f ∧
      (∀ t : ℝ, z < t → ∀ σ ∈ localUpperRamificationGroup F M t, f σ = 1) ∧
      ∀ σ ∈ localUpperRamificationGroup F M 0, fixes_finite S (γ (f σ)) ∧
        ∀ x, σ (i (r x)) = i (r x) ↔ trace n (readDigit v (a x) * α (f σ)^8) = 0

variable [FiniteDimensional F C] [IsGalois F C] [CharZero F]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation C)]

theorem finish {r : X → D} {a u : X → A} {n : ℕ}
    {c : B →+* S} {γ : P → S ≃+* S} {α : P → B} {z : ℝ}
    (hu : Irreducible (2:A)) (h0 : localUpperRamificationGroup F C 0 = ⊥)
    (hunit : ∀ x, IsUnit (u x)) (hr : ∀ x, r x ^2 = algebraMap C D (u x:C))
    (h : ∃ v, Marked F F (tests D r) (detects T C a n c γ α v) z) :
    MarkedUnits T F C D r a n c γ α z := by
  obtain ⟨v,M,hM,hA,hfin,hgal,j,hj,f,hf,hb,hs⟩ := h
  let : CharZero C := charZero_of_injective_algebraMap (algebraMap F C).injective
  let : Algebra C M := (j.comp (algebraMap C D)).toAlgebra
  let : IsScalarTower F C M := IsScalarTower.of_algebraMap_eq (fun x => by
    change algebraMap F M x = j (algebraMap C D (algebraMap F C x))
    rw [← IsScalarTower.algebraMap_apply F C D,hj]
    rfl)
  let : FiniteDimensional C M := FiniteDimensional.right F C M
  let : IsGalois C M := IsGalois.tower_top_of_isGalois F C M
  let i : D →ₐ[C] M := { j with commutes' := fun _ => rfl }
  refine ⟨v,M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    i,f,hf,hb,?_⟩
  intro g hg
  refine ⟨(hs none (by simp [tests]) g hg).mp (by simp [tests]),?_⟩
  intro x
  apply hs (some x) _ g hg
  intro σ hσ
  have hx : j (r x)^2 = algebraMap C M (u x:C) := by rw [← map_pow,hr]; rfl
  exact fix_unramified F C M h0 hu (hunit x) hx hσ

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
