module

public import UnitDistance.Ihara.Six.Simple

@[expose] public section

/-!
# The elliptic place over infinity

With t = x⁻¹, π = t² y, the equation at infinity is
π² = t + t³ + t² π. It is simple in t at the origin.
-/

namespace UnitDistance.Ihara.Six.Ram
open Seed Series LaurentSeries PowerSeries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable (R : Type) [Field R] [CharP R 2]

theorem branch_zero :
    ∃ b : R⟦X⟧, b^3+X*b^2+b = X^2 ∧ constantCoeff b = 0 := by
  let : IsAdicComplete (atZero R) R⟦X⟧ := by unfold atZero; infer_instance
  let U := (Polynomial.X : Polynomial R⟦X⟧)
  let p := U^3 + (Polynomial.C X * U^2 + U - Polynomial.C (X^2))
  have hm : p.Monic := by
    apply Polynomial.monic_X_pow_add
    unfold U
    compute_degree!
  have hz : p.eval 0 ∈ atZero R := by
    rw [atZero_iff]
    simp [p,U]
  have hd : IsUnit (Ideal.Quotient.mk (atZero R) (p.derivative.eval 0)) := by
    unfold p
    rw [Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_C]
    simp [U]
  obtain ⟨b,hb,hc⟩ := HenselianRing.is_henselian p hm 0 hz hd
  rw [atZero_iff,sub_zero] at hc
  have he : b^3 + (X*b^2 + b - X^2) = 0 := by
    simpa only [Polynomial.IsRoot.def,p,U,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C] using hb
  exact ⟨b,by linear_combination he,hc⟩

theorem elliptic : Nonempty (Ram ((param R)⁻¹^3+(param R)⁻¹) 2) := by
  obtain ⟨b,hb,hc⟩ := branch_zero R
  let t := param R
  let β := inc R b
  have ht : t ≠ 0 := param_ne R
  have he : β^3 + t*β^2 + β = t^2 := by
    have h := congrArg (inc R) hb
    simp only [map_add,map_pow,map_mul] at h
    exact h
  have hβ : Red β 0 := ⟨b,rfl,hc⟩
  have hu : Red (β^2+t*β+1) 1 := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] using
      (((hβ.pow 2).add ((param_zero R).mul hβ)).add Red.one)
  have hv : val R β = val R (param R)^2 := by
    have h := congrArg (val R) (show β*(β^2+t*β+1) = t^2 by linear_combination he)
    rwa [map_mul,hu.unit one_ne_zero,mul_one,map_pow] at h
  have hne : β ≠ 0 := (val R).ne_zero_iff.mp
    (hv.trans_ne (pow_ne_zero _ ((val R).ne_zero_iff.mpr ht)))
  obtain ⟨σ,hs⟩ := Substitution.lift hv
  refine ⟨⟨σ,0,t/β^2,?_,?_⟩⟩
  · rw [map_add,map_pow,map_inv₀,hs]
    field_simp
    <;> linear_combination -he + β^2 * Code.twice t
  · rw [hs,map_zero,sub_zero,mul_div_cancel₀ _ (pow_ne_zero _ hne)]

end
end UnitDistance.Ihara.Six.Ram
