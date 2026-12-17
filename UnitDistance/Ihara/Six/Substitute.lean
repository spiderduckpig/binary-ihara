module

public import UnitDistance.Ihara.AboveLaurent
public import UnitDistance.Ihara.Approximation
public import Mathlib.RingTheory.PowerSeries.Substitution

@[expose] public section

/-!
# Substituting a series of order two

This realizes a ramified quadratic local model inside another Laurent
series field while fixing the constant series pointwise.
-/
namespace UnitDistance.Ihara.Six
open Seed Series LaurentSeries PowerSeries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {R : Type} [Field R]

structure Substitution (R : Type) [Field R] where
  e : R⸨X⸩ →+* R⸨X⸩
  above : AboveLaurent (val R) e
  scale : val R (e (param R)) = val R (param R) ^ 2
  fixed : ∀ r : R, e (inc R (C r)) = inc R (C r)

namespace Substitution

theorem lift {β : R⸨X⸩} (h : val R β = val R (param R) ^ 2) :
    ∃ e : Substitution R, e.e (param R) = β := by
  have hp := (val R).pos_iff.mpr (param_ne R)
  have hβ : β ≠ 0 := (val R).ne_zero_iff.mp (h.trans_ne (pow_pos hp _).ne')
  have hs : val R β < 1 := by
    rw [h,pow_two]
    exact (mul_le_of_le_one_right zero_le (param_small R).le).trans_lt (param_small R)
  obtain ⟨b,hb,hb'⟩ := Red.small.mpr hs
  have hsub : HasSubst b := by
    change IsNilpotent (constantCoeff b)
    rw [hb']
    exact IsNilpotent.zero
  let g : R⟦X⟧ →ₐ[R] R⟦X⟧ := substAlgHom hsub
  let a := (inc R).comp g.toRingHom
  have hx : a X = β := by
    change inc R (substAlgHom hsub (X : R⟦X⟧)) = β
    rw [substAlgHom_X]
    exact hb
  have hu : ∀ y : Submonoid.powers (X : R⟦X⟧), IsUnit (a y) := by
    rintro ⟨_,n,rfl⟩
    change IsUnit (a (X^n))
    rw [map_pow,hx]
    exact (isUnit_iff_ne_zero.mpr hβ).pow _
  let e : R⸨X⸩ →+* R⸨X⸩ := IsLocalization.lift hu
  have he (x : R⟦X⟧) : e (inc R x) = a x := IsLocalization.lift_eq hu x
  have ht : e (param R) = β := (he X).trans hx
  have hi (x : R⸨X⸩) (h : val R x ≤ 1) : val R (e x) ≤ 1 := by
    obtain ⟨y,rfl⟩ := (integral_iff _).mp h
    rw [he]
    exact integral (g y)
  have ha : AboveLaurent (val R) e := by
    intro x
    refine ⟨fun h' => ?_,hi x⟩
    by_contra! hx'
    have hinv : val R x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx'
    have hq := hi _ ((Red.divisible rfl).mp (Red.small.mpr hinv))
    rw [map_div₀ e, ht,map_div₀,div_le_one₀ ((val R).pos_iff.mpr hβ)] at hq
    have hx0 : x ≠ 0 := (val R).ne_zero_iff.mp (zero_lt_one.trans hx').ne'
    have hu' := (mul_le_of_le_one_right (a:=val R (e x⁻¹)) zero_le h').trans_lt (hq.trans_lt hs)
    rw [← map_mul,← map_mul,inv_mul_cancel₀ hx0,map_one,map_one] at hu'
    exact lt_irrefl _ hu'
  have hc (r : R) : e (inc R (C r)) = inc R (C r) := by
    rw [he]
    exact congrArg (inc R) (g.commutes r)
  exact ⟨⟨e,ha,ht ▸ h,hc⟩,ht⟩

variable (σ : Substitution R)

theorem grid (x : R⸨X⸩) :
    Local.OnGrid (val R) (val R (param R) ^ 2) (σ.e x) := by
  intro hx
  obtain ⟨n,hn⟩ := σ.above.value x hx
  exact ⟨-n,by rw [hn,map_inv₀,map_inv₀,σ.scale,inv_zpow,zpow_neg]⟩

end Substitution

end
end UnitDistance.Ihara.Six
