module

public import UnitDistance.BinaryTower.TransportAbsolute

@[expose] public section

/-! An explicit finite kernel field inside the chosen algebraic
closure certifies the upper cutoff for every downstream quotient. -/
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

variable {C M Ω P Q : Type} [Field C] [Field M] [Field Ω] [Group P] [Group Q]
    [Algebra C M] [Algebra C Ω] [FiniteDimensional C M] [IsGalois C M]
    [ValuativeRel C] [TopologicalSpace C] [IsNonarchimedeanLocalField C]

def Through (p : Gal(Ω/C) →* P) (z : ℝ) : Prop :=
  ∃ (E : IntermediateField C Ω) (_ : FiniteDimensional C E) (_ : IsGalois C E),
    E.fixingSubgroup ≤ p.ker ∧ ∀ r > z, localUpperRamificationGroup C E r = ⊥

theorem Through.map {f : Gal(Ω/C) →* P} {z : ℝ} (h : Through f z) (q : P →* Q) :
    Through (q.comp f) z := by
  obtain ⟨E,hf,hg,hk,hb⟩ := h
  refine ⟨E,hf,hg,?_,hb⟩
  intro σ hσ
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,show f σ = 1 from hk hσ,map_one]

variable (i : M →ₐ[C] Ω) (p : Gal(M/C) →* P)

theorem through_pull {z : ℝ}
    (hb : ∀ t : ℝ, z < t → ∀ g ∈ localUpperRamificationGroup C M t, p g = 1) :
    Through (p.comp (pull i)) z := by
  let A := IntermediateField.fixedField p.ker
  let j := i.comp A.val
  let e := j.equivFieldRange
  let : FiniteDimensional C j.fieldRange := e.toLinearEquiv.finiteDimensional
  let : IsGalois C j.fieldRange := IsGalois.of_algEquiv e
  refine ⟨j.fieldRange,inferInstance,inferInstance,?_,?_⟩
  · intro σ hs
    change pull i σ ∈ p.ker
    rw [← IntermediateField.fixingSubgroup_fixedField p.ker]
    intro x
    change (pull i σ) (x:M) = (x:M)
    exact i.injective ((pull_apply i σ x).trans (hs ⟨j x,⟨x,rfl⟩⟩))
  intro t ht
  rw [← localUpperRamificationGroup_map_autCongr C A _ e,← upper_restrict C A M]
  have h : (localUpperRamificationGroup C M t).map (res C A M) = ⊥ := by
    apply bot_unique
    rintro _ ⟨g,hg,rfl⟩
    change g ∈ (AlgEquiv.restrictNormalHom A : Gal(M/C) →* Gal(A/C)).ker
    rw [A.restrictNormalHom_ker]
    exact (IntermediateField.fixingSubgroup_fixedField p.ker).symm ▸
      (show g ∈ p.ker from hb t ht g hg)
  rw [h,Subgroup.map_bot]

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
