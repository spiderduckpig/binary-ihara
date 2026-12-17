module

public import UnitDistance.Ihara.Different.Transport
public import UnitDistance.BinaryTower.LaurentDVR
public import Ihara.OrderIntegral

@[expose] public section

/-! # Calibration of the two orders

The order defined by the field norm has value one on the original
power series parameter. The integral order on the extension has value
equal to the ramification index there. Comparing the two on
a uniformizer gives the conversion on the entire valuation ring,
including the zero convention used for the identity automorphism.
-/

namespace UnitDistance.Ihara.Different
open _root_.Ihara.Ram LaurentSeries IsDiscreteValuationRing
open BinaryTower.Slope.Coordinates BinaryTower.Ramification.Local
open RamificationTheory.HilbertRamification.Higher ValuationTheory.DiscreteValuationField
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

section Comparison

variable {A E : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field E]
    (w : OrderFn E) (j : A →+* E) (hj : Function.Injective j) (hw : ∀ x, 0 ≤ w.v (j x))

include hj hw in
theorem order_uniformizer {π : A} (hp : Irreducible π) (x : A) :
    w.v (j x) = ((addVal A x).toNat : ℚ) * w.v (j π) := by
  by_cases hx : x = 0
  · simp [hx, w.zero]
  obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hp
  have hu : j u ≠ 0 := (u.isUnit.map j).ne_zero
  have hz : w.v (j u) = 0 := by
    have h := w.mul hu ((u⁻¹).isUnit.map j).ne_zero
    rw [← map_mul, Units.mul_inv, map_one, w.one] at h
    linarith [hw u, hw ↑(u⁻¹)]
  have hn : j (π ^ n) ≠ 0 :=
    (map_ne_zero_iff j hj).mpr (pow_ne_zero n hp.ne_zero)
  rw [map_mul, w.mul hu hn, hz, zero_add, map_pow, w.pow, addVal_mul,
    addVal_eq_zero_of_unit, zero_add, hp.addVal_pow, ENat.toNat_natCast]

include hj hw in
theorem order_calibrated {t : A} {e : ℕ} (he : 0 < e)
    (ht : addVal A t = (e : ℕ∞)) (hone : w.v (j t) = 1) (x : A) :
    w.v (j x) = ((addVal A x).toNat : ℚ) / e := by
  obtain ⟨π, hp⟩ := exists_irreducible A
  rw [order_uniformizer w j hj hw hp, ht, ENat.toNat_natCast] at hone
  rw [order_uniformizer w j hj hw hp, eq_div_iff (Nat.cast_ne_zero.mpr he.ne')]
  calc
    _ = ((addVal A x).toNat : ℚ) * (e * w.v (j π)) := by ring
    _ = _ := by rw [hone, mul_one]

end Comparison

attribute [local instance] algebra finite galois

variable {R E : Type} [Field R] [Field E] [Algebra (Laurent R) E]
    {target : DVF.{0,0} E} [(laurentBase R).valuation.HasExtension target.valuation]
    [FiniteDimensional (Laurent R) E] [IsGalois (Laurent R) E]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      (laurentBase R).toDVF target)

local notation "O" => target.valuationSubring
local notation "A" => CompleteDVF.valuationSubring (laurentBase R)

include h in
theorem order_nonneg (x : O) : 0 ≤ (order R E).v (x : E) := by
  let : Algebra (PowerSeries R) E :=
    ((algebraMap R⸨X⸩ E).comp (algebraMap (PowerSeries R) R⸨X⸩)).toAlgebra
  let : IsScalarTower (PowerSeries R) R⸨X⸩ E :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc : (algebraMap (PowerSeries R) E).comp (seriesRing R).symm.toRingHom =
      (algebraMap O E).comp (algebraMap A O) := by
    apply RingHom.ext
    intro a
    obtain ⟨f, rfl⟩ := (seriesRing R).surjective a
    change algebraMap R⸨X⸩ E (algebraMap (PowerSeries R) R⸨X⸩
      ((seriesRing R).symm (seriesRing R f))) = _
    rw [RingEquiv.symm_apply_apply, algebraMap_eq, baseEquiv_powerSeries]
    rfl
  have hx : IsIntegral A x := target_valuationSubring_element_isIntegral_of_uniqueExtension h x
  exact (order R E).atLeast_zero.mp (order_of_integral R E
    (IsIntegral.map_of_comp_eq _ _ hc hx))

variable [Algebra.IsSeparable (laurentBase R).residueField target.residueField]

/-- Conversion from the order in the extension DVR to the base-normalized order. -/
theorem order_eq_addVal (x : O) :
    (order R E).v (x : E) = ((addVal O x).toNat : ℚ) / Nat.card (lowerRamificationGroup h 0) := by
  have ht := time_order h (parameter_irreducible R)
  refine order_calibrated (order R E) (algebraMap O E) (fun _ _ he => Subtype.ext he)
    (order_nonneg h) Nat.card_pos ht ?_ x
  have hX : (order R E).v (algebraMap R⸨X⸩ E
      (algebraMap (PowerSeries R) R⸨X⸩ PowerSeries.X)) = 1 := by
    rw [order_base]
    change (((PowerSeries.X : PowerSeries R) : R⸨X⸩).order : ℚ) = 1
    rw [PowerSeries.coe_X, HahnSeries.order_single one_ne_zero, Int.cast_one]
  rw [algebraMap_eq, baseEquiv_powerSeries] at hX
  exact hX

end
end UnitDistance.Ihara.Different
