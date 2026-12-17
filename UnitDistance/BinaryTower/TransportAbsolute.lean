module

public import UnitDistance.BinaryTower.TransportTower

public import Mathlib.FieldTheory.Galois.Profinite

@[expose] public section

/-! Pull finite local actions back to any algebraic closure.
All assertions are expressed with a specified embedding of the
finite field into that closure. The kernel field provides a
finite witness for the upper bound. -/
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

variable {C M Ω : Type} [Field C] [Field M] [Field Ω]
    [Algebra C M] [Algebra C Ω] [FiniteDimensional C M] [IsGalois C M]
    (i : M →ₐ[C] Ω)

def pull : Gal(Ω/C) →* Gal(M/C) :=
  let e := i.equivFieldRange
  let : IsGalois C i.fieldRange := IsGalois.of_algEquiv e
  (AlgEquiv.autCongr e).symm.toMonoidHom.comp (AlgEquiv.restrictNormalHom i.fieldRange)

theorem pull_apply (g : Gal(Ω/C)) (x : M) : i (pull i g x) = g (i x) := by
  let e := i.equivFieldRange
  let : IsGalois C i.fieldRange := IsGalois.of_algEquiv e
  change i.fieldRange.val (e (e.symm ((g.restrictNormal i.fieldRange) (e x)))) = _
  rw [e.apply_symm_apply]
  exact g.restrictNormal_commutes i.fieldRange (e x)

theorem pull_surjective [IsAlgClosure C Ω] : Function.Surjective (pull i) := by
  let e := i.equivFieldRange
  let : IsGalois C i.fieldRange := IsGalois.of_algEquiv e
  exact (AlgEquiv.autCongr e).symm.surjective.comp
    (AlgEquiv.restrictNormalHom_surjective Ω)

theorem pull_continuous [IsAlgClosure C Ω] [CharZero C] : Continuous (pull i) := by
  let e := i.equivFieldRange
  let : FiniteDimensional C i.fieldRange := e.toLinearEquiv.finiteDimensional
  let : IsGalois C i.fieldRange := IsGalois.of_algEquiv e
  exact (continuous_of_discreteTopology (f:=(AlgEquiv.autCongr e).symm)).comp
    (InfiniteGalois.restrictNormalHom_continuous i.fieldRange)

theorem pull_ker (g : Gal(Ω/C)) : pull i g = 1 ↔ g ∈ i.fieldRange.fixingSubgroup := by
  constructor
  · intro h x
    obtain ⟨y,hy⟩ := x.property
    change g x.val = x.val
    rw [← hy]
    change g (i y) = i y
    rw [← pull_apply,h]
    rfl
  intro h
  apply AlgEquiv.ext
  intro y
  exact i.injective ((pull_apply i g y).trans (h ⟨i y,⟨y,rfl⟩⟩))

section
variable {F : Type} [Field F] [Algebra F C] [Algebra F M] [Algebra F Ω]
  [IsScalarTower F C M] [IsScalarTower F C Ω] [IsGalois F C] [IsGalois F M]
  [FiniteDimensional F M]

theorem pull_inc (x : Gal(Ω/C)) :
    pull (i.restrictScalars F) (inc F C Ω x) = inc F C M (pull i x) := by
  apply AlgEquiv.ext
  intro y
  exact (i.restrictScalars F).injective
    ((pull_apply (i.restrictScalars F) (inc F C Ω x) y).trans (pull_apply i x y).symm)

theorem pull_action (g : Gal(Ω/F)) (x : Gal(Ω/C)) :
    pull i (action F C Ω g x) = action F C M (pull (i.restrictScalars F) g) (pull i x) := by
  apply inc_inj F C M
  rw [← pull_inc,action_spec,map_mul,map_mul,map_inv,pull_inc,action_spec]

end

variable [ValuativeRel C] [TopologicalSpace C] [IsNonarchimedeanLocalField C]

def Above (C Ω : Type) [Field C] [Field Ω] [Algebra C Ω] [ValuativeRel C] [TopologicalSpace C]
    [IsNonarchimedeanLocalField C] (t : ℝ) : Subgroup Gal(Ω/C) where
  carrier := {g | ∀ (A : IntermediateField C Ω) [FiniteDimensional C A] [IsGalois C A],
    AlgEquiv.restrictNormalHom A g ∈ localUpperRamificationGroup C A t}
  one_mem' A _ _ := by rw [map_one]; exact Subgroup.one_mem _
  mul_mem' hg hh A _ _ := by rw [map_mul]; exact Subgroup.mul_mem _ (hg A) (hh A)
  inv_mem' hg A _ _ := by rw [map_inv]; exact Subgroup.inv_mem _ (hg A)

theorem pull_upper {g : Gal(Ω/C)} {t : ℝ} (hg : g ∈ Above C Ω t) :
    pull i g ∈ localUpperRamificationGroup C M t := by
  let e := i.equivFieldRange
  let : FiniteDimensional C i.fieldRange := e.toLinearEquiv.finiteDimensional
  let : IsGalois C i.fieldRange := IsGalois.of_algEquiv e
  have h := hg i.fieldRange
  rw [← localUpperRamificationGroup_map_autCongr C M _ e] at h
  obtain ⟨y,hy,he⟩ := h
  change (AlgEquiv.autCongr e).symm (AlgEquiv.restrictNormalHom i.fieldRange g) ∈ _
  rw [← he]
  change (AlgEquiv.autCongr e).symm (AlgEquiv.autCongr e y) ∈ _
  rwa [MulEquiv.symm_apply_apply]

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
