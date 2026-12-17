module

public import UnitDistance.Ihara.Six.Ramified
public import UnitDistance.Ihara.Six.Smooth

@[expose] public section

/-!
# A reduced simple pole

Subtract a root of the regular term of zero residue. The equation is
then z²+z = a/t + b. Setting z = 1/π gives the required substitution
t = a π²/(1+π+b π²) without recursive extraction of roots.
-/

namespace UnitDistance.Ihara.Six.Ram
open Seed Series LaurentSeries PowerSeries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {R : Type} [Field R] [CharP R 2] {c : R⸨X⸩}

abbrev constant (a : R) := inc R (C a)

omit [CharP R 2] in
theorem at_zero (a : R) : Red (constant a) a := ⟨_,rfl,constantCoeff_C _⟩

omit [CharP R 2] in
theorem param_zero (R : Type) [Field R] : Red (param R) 0 := Red.small.mpr (param_small _)

theorem simple_model {a : R} (ha : a ≠ 0) (b : R) :
    Nonempty (Ram (constant a / param R + constant b) 1) := by
  let t := param R
  let A := constant a
  let B := constant b
  let D := 1+t+B*t^2
  have hd : Red D 1 := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
      ((Red.one.add (param_zero R)).add ((at_zero b).mul ((param_zero R).pow 2)))
  have hv := hd.unit one_ne_zero
  have hne : D ≠ 0 := (val R).ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have hvA : val R A = 1 := (at_zero a).unit ha
  have hA : A ≠ 0 := (val R).ne_zero_iff.mp (hvA.trans_ne one_ne_zero)
  have ht : t ≠ 0 := param_ne R
  obtain ⟨σ,he⟩ := Substitution.lift (β:=A*t^2/D) (by
    rw [map_div₀,map_mul,map_pow,hv,hvA,one_mul,div_one])
  refine ⟨⟨σ,0,t⁻¹,?_,?_⟩⟩
  · rw [map_add,map_div₀,σ.fixed,σ.fixed,he]
    change (t⁻¹)^2+t⁻¹ = A/(A*t^2/D)+B
    have he' : A/(A*t^2/D) = D/t^2 := by field_simp
    rw [he']
    unfold D
    field_simp
    <;> linear_combination -t^2 * Code.twice B
  · rw [pow_one,map_zero,sub_zero,map_mul,σ.scale,map_inv₀,pow_two,mul_assoc,
      mul_inv_cancel₀ ((val R).ne_zero_iff.mpr ht),mul_one]

theorem simple (hc : val R (c*param R) = 1) : Nonempty (Ram c 1) := by
  obtain ⟨a,ha⟩ := Red.of_integral hc.le
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact hc.not_lt (Red.small.mp ha)
  let d := c - constant a / param R
  have hd : Red (param R * d) 0 := by
    unfold d
    rw [mul_sub,mul_div_cancel₀ _ (param_ne R),mul_comm]
    simpa only [sub_self] using ha.sub (at_zero a)
  obtain ⟨b,hb⟩ := Red.of_integral ((Red.cancel rfl).mp hd)
  have h := hb.sub (at_zero b)
  rw [sub_self] at h
  obtain ⟨w,hw,_⟩ := Family.solve h (show (0:R)^2+0 = 0 by simp)
  obtain ⟨r⟩ := simple_model ha₀ b
  refine ⟨r.translate w ?_⟩
  rw [hw]
  unfold d
  linear_combination Code.twice (constant a / param R + constant b - c)

end
end UnitDistance.Ihara.Six.Ram
