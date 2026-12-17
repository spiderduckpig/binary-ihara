module

public import UnitDistance.BinaryTower.Taylor
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-! Formal substitution t ↦ t h(u). The coefficient of t^b u^a
is computed directly, for both the parameter at zero and its inverse
at the pole. -/
namespace UnitDistance.BinaryTower.Slope.Hasse
open PowerSeries Finset
set_option autoImplicit false
set_option maxHeartbeats 830000
noncomputable section

variable {B : Type*} [CommRing B]

def dilate (h z : PowerSeries B) : PowerSeries (PowerSeries B) :=
  PowerSeries.mk fun a => PowerSeries.mk fun b => coeff a (h^b) * coeff b z

theorem entry (h z : PowerSeries B) (a b : ℕ) :
    coeff b (coeff a (dilate h z)) = coeff a (h^b) * coeff b z := by
  rw [dilate,coeff_mk,coeff_mk]

theorem dilate_mul (h z w : PowerSeries B) :
    dilate h (z*w) = dilate h z * dilate h w := by
  ext a b
  rw [entry,coeff_mul,mul_sum,coeff_mul,map_sum]
  simp only [coeff_mul]
  rw [sum_comm (s:=antidiagonal a)]
  apply sum_congr rfl
  intro i hi
  have he := mem_antidiagonal.mp hi
  rw [← he,pow_add,coeff_mul,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [entry,entry]
  ring

theorem dilate_C (h : PowerSeries B) (b : B) :
    dilate h (PowerSeries.C b) = PowerSeries.C (PowerSeries.C b) := by
  ext i j
  rw [entry,coeff_C,coeff_C]
  by_cases hj : j = 0
  · subst j
    rw [pow_zero,coeff_one]
    split <;> simp
  · split_ifs <;> simp_all [coeff_C]

def stretch (h : PowerSeries B) : PowerSeries B →+* PowerSeries (PowerSeries B) where
  toFun := dilate h
  map_one' := by simpa using dilate_C h 1
  map_zero' := by simpa using dilate_C h 0
  map_add' z w := by ext; simp only [entry,map_add,mul_add]
  map_mul' := dilate_mul h

theorem start {h : PowerSeries B} (hh : constantCoeff h = 1) (z : PowerSeries B) :
    constantCoeff (stretch h z) = z := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  ext j
  change coeff j (coeff 0 (dilate h z)) = _
  rw [entry,coeff_zero_eq_constantCoeff_apply,map_pow,hh,one_pow,one_mul]

theorem parameter (h : PowerSeries B) :
    stretch h X = PowerSeries.C X * PowerSeries.map PowerSeries.C h := by
  ext i j
  change coeff j (coeff i (dilate h X)) = _
  rw [entry,coeff_X,coeff_C_mul,coeff_map,mul_comm X,coeff_C_mul,coeff_X]
  split
  · subst j; rw [pow_one]
  · simp

theorem positive (z : PowerSeries B) (a : ℕ) :
    coeff a (stretch (1+X) z) = D a z := by
  ext b
  change coeff b (coeff a (dilate (1+X) z)) = _
  rw [entry,D_coeff,nsmul_eq_mul]
  have he := Polynomial.coeff_one_add_X_pow B b a
  rw [← Polynomial.coeff_coe] at he
  simp only [Polynomial.coe_pow,Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_X] at he
  rw [he]

end
end UnitDistance.BinaryTower.Slope.Hasse
