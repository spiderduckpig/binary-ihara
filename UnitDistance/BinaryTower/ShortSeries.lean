module

public import UnitDistance.BinaryTower.ScaleOrder
public import UnitDistance.BinaryTower.LaurentDVR
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

/-! A residue section in characteristic two modulo the eighth power,
and substitution of the mixed-characteristic uniformizer. Only a
map in this direction is needed. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
set_option autoImplicit false
set_option maxHeartbeats 1090000
noncomputable section

open PowerSeries ValuationTheory.DiscreteValuationField
open UnitDistance.BinaryTower.Ramification.Local
variable {B V : Type} [Field B] [CommRing V]

def shortSeries (f : B →+* V) (x : V) (hx : x^8 = 0) : PowerSeries B →+* V where
  toFun a := Polynomial.eval₂RingHom f x (trunc 8 a)
  map_zero' := by simp
  map_one' := by rw [trunc_one 7,map_one]
  map_add' a b := by rw [map_add,map_add]
  map_mul' a b := by
    have hd : Polynomial.X^8 ∣
        (trunc 8 (a*b) - trunc 8 a * trunc 8 b) := by
      rw [Polynomial.X_pow_dvd_iff]
      intro j hj
      rw [Polynomial.coeff_sub,coeff_trunc,if_pos hj,coeff_mul_eq_coeff_trunc_mul_trunc a b hj,
        ← Polynomial.coe_mul,Polynomial.coeff_coe,sub_self]
    obtain ⟨p,hp⟩ := hd
    rw [← map_mul,← sub_eq_zero,← map_sub,hp,map_mul,map_pow,
      show Polynomial.eval₂RingHom f x Polynomial.X = x from Polynomial.eval₂_X _ _,hx,zero_mul]

@[simp] theorem shortSeries_parameter (f : B →+* V) (x : V) (hx : x^8 = 0) :
    shortSeries f x hx PowerSeries.X = x := by
  change Polynomial.eval₂RingHom f x (trunc 8 PowerSeries.X) = _
  rw [trunc_X 6,show Polynomial.eval₂RingHom f x Polynomial.X = x from Polynomial.eval₂_X _ _]

variable {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

theorem residue_two (h : (2:A) ∈ (IsLocalRing.maximalIdeal A)^1) :
    CharP (ResidueField A) 2 := by
  rw [pow_one] at h
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  simpa only [map_ofNat,Nat.cast_ofNat] using (residue_eq_zero_iff (2:A)).mpr h

theorem coeff_section (h : (2:A) ∈ (IsLocalRing.maximalIdeal A)^8) :
    Nonempty (ResidueField A →+* CutRing A 8) := by
  let : Nontrivial (CutRing A 8) := (toResidue (R:=A) (show 1 ≤ 8 by decide)).domain_nontrivial
  let : CharP (CutRing A 8) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    (by simpa only [map_ofNat,Nat.cast_ofNat] using (red_eq_zero 8 (2:A)).mpr h)
  refine ⟨Ideal.Quotient.lift _ ((iterateFrobenius (CutRing A 8) 2 3).comp (red 8)) ?_⟩
  intro a ha
  rw [RingHom.comp_apply,iterateFrobenius_def,← map_pow]
  exact (red_eq_zero _ _).mpr (Ideal.pow_mem_pow ha 8)

theorem base_section (h : (2:A) ∈ (IsLocalRing.maximalIdeal A)^8)
    {p : A} (hp : Irreducible p) :
    ∃ f : (laurentBase (ResidueField A)).valuationSubring →+* CutRing A 8,
      f (seriesRing (ResidueField A) X) = red 8 p := by
  obtain ⟨g⟩ := coeff_section h
  have hm : p ∈ IsLocalRing.maximalIdeal A := by
    rw [hp.maximalIdeal_eq,Ideal.mem_span_singleton]
  have hx : (red 8 p)^8 = 0 := by
    rw [← map_pow,red_eq_zero]
    exact Ideal.pow_mem_pow hm 8
  refine ⟨(shortSeries g _ hx).comp (seriesRing _).symm.toRingHom,?_⟩
  simp [shortSeries_parameter]

end
end UnitDistance.BinaryTower.Ramification.Compare
