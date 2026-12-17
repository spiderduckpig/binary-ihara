module

public import UnitDistance.BinaryTower.RationalPlace
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.Ramification.LocalField.BaseChange
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

/-! # Change of Laurent series model

The Taylor extension is over the abstract fraction field of the power
series ring. Use the same extension field over Hahn's Laurent series,
with exactly the same automorphisms on the underlying field.
-/

namespace UnitDistance.Ihara.Different
open LaurentSeries BinaryTower.Slope.Coordinates
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (R E : Type) [Field R] [Field E] [Algebra (Laurent R) E]

/-- The unique change of model fixing every power series. -/
def baseEquiv : R⸨X⸩ ≃+* Laurent R :=
  (FractionRing.algEquiv (PowerSeries R) R⸨X⸩).symm.toRingEquiv

theorem baseEquiv_powerSeries (f : PowerSeries R) :
    baseEquiv R (algebraMap (PowerSeries R) R⸨X⸩ f) = incl R f :=
  (FractionRing.algEquiv (PowerSeries R) R⸨X⸩).symm.commutes f

/-- Pull the given algebra structure back along the change of model. -/
abbrev algebra : Algebra R⸨X⸩ E :=
  ((algebraMap (Laurent R) E).comp (baseEquiv R).toRingHom).toAlgebra

attribute [local instance] algebra

theorem algebraMap_eq (x : R⸨X⸩) :
    algebraMap R⸨X⸩ E x = algebraMap (Laurent R) E (baseEquiv R x) := rfl

theorem comp_eq :
    (algebraMap R⸨X⸩ E).comp (baseEquiv R).symm.toRingHom =
      (RingEquiv.refl E).toRingHom.comp (algebraMap (Laurent R) E) := by
  apply RingHom.ext
  intro x
  exact congrArg (algebraMap (Laurent R) E) ((baseEquiv R).apply_symm_apply x)

/-- Identifying automorphisms leaves the action on the extension unchanged. -/
def gal : Gal(E/R⸨X⸩) ≃* Gal(E/Laurent R) :=
  RamificationTheory.LocalField.galoisGroupEquivOfBaseRingEquiv
    R⸨X⸩ (Laurent R) E (baseEquiv R) (fun _ => rfl)

@[simp] theorem gal_apply (g : Gal(E/R⸨X⸩)) (x : E) : gal R E g x = g x := rfl

@[simp] theorem gal_symm_apply (g : Gal(E/Laurent R)) (x : E) :
    (gal R E).symm g x = g x := rfl

theorem finite [FiniteDimensional (Laurent R) E] : FiniteDimensional R⸨X⸩ E :=
  Module.Finite.of_equiv_equiv (baseEquiv R).symm (RingEquiv.refl E) (comp_eq R E)

theorem finrank_eq : Module.finrank (Laurent R) E = Module.finrank R⸨X⸩ E :=
  Algebra.finrank_eq_of_equiv_equiv (baseEquiv R).symm (RingEquiv.refl E) (comp_eq R E)

theorem galois [IsGalois (Laurent R) E] : IsGalois R⸨X⸩ E :=
  IsGalois.of_equiv_equiv (f := (baseEquiv R).symm) (g := RingEquiv.refl E) (comp_eq R E)

end
end UnitDistance.Ihara.Different
