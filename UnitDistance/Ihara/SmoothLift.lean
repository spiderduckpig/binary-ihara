module

public import UnitDistance.Ihara.CubicSeries
public import UnitDistance.Ihara.FiberExistence
public import Mathlib.RingTheory.Henselian

@[expose] public section

/-!
# Smooth places of the seed

Use w/D and the four original Artin–Schreier generators. Their
right hand sides are polynomials in b = B/D, c = 1/D and e = x/D.
These three functions are regular even at infinity.
-/

namespace UnitDistance.Ihara.Series
open PowerSeries LaurentSeries Seed Code
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [CharP K 2]

theorem lift_as {c : K⟦X⟧} {r : K} (hr : r^2 + r = constantCoeff c) :
    ∃ z : K⟦X⟧, z^2+z = c ∧ constantCoeff z = r := by
  letI : IsAdicComplete (atZero K) K⟦X⟧ := by unfold atZero; infer_instance
  let f : Polynomial K⟦X⟧ := Polynomial.X^2 - (Polynomial.X + Polynomial.C c)
  have hm : f.Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X_add_C]
    exact_mod_cast (by decide : 1 < (2:ℕ))
  have hz : f.eval (C r) ∈ atZero K := by
    rw [atZero_iff]
    simp only [f,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_add,Polynomial.eval_C,map_sub,map_pow,constantCoeff_C,map_add,← hr]
    linear_combination -(twice r)
  have hd : IsUnit (Ideal.Quotient.mk (atZero K) (f.derivative.eval (C r))) := by
    have htwo := congrArg (Ideal.Quotient.mk (atZero K)) (twice (1:K⟦X⟧))
    rw [map_add,map_one,map_zero] at htwo
    simp [f,htwo]
    rw [neg_eq_of_add_eq_zero_left htwo]
    exact isUnit_one
  obtain ⟨z,hz,hc⟩ := HenselianRing.is_henselian f hm (C r) hz hd
  rw [atZero_iff,map_sub,constantCoeff_C,sub_eq_zero] at hc
  have he : z^2 - (z + c) = 0 := by
    simpa only [Polynomial.IsRoot.def,f,Polynomial.eval_sub,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_add,Polynomial.eval_C] using hz
  exact ⟨z,by rw [sub_eq_zero.mp he,add_comm z c,add_assoc,twice,add_zero],hc⟩

omit [CharP K 2] in
theorem inc_inv {a : K⟦X⟧} (ha : constantCoeff a ≠ 0) :
    inc K a⁻¹ = (inc K a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul,PowerSeries.inv_mul_cancel _ ha,map_one]

structure Regular (x : K⸨X⸩) (y ze z0 z1 z2 : K) where
  roots : Roots x
  Y : K⟦X⟧
  E : K⟦X⟧
  A : K⟦X⟧
  B' : K⟦X⟧
  G : K⟦X⟧
  hy : inc K Y = roots.w / D x
  he : inc K E = roots.ze
  h0 : inc K A = roots.z0
  h1 : inc K B' = roots.z1
  h2 : inc K G = roots.z2
  ry : constantCoeff Y = y
  re : constantCoeff E = ze
  r0 : constantCoeff A = z0
  r1 : constantCoeff B' = z1
  r2 : constantCoeff G = z2

theorem lift_five {x : K⸨X⸩} (hd : D x ≠ 0)
    (b c e : K⟦X⟧) (hb : inc K b = B x / D x)
    (hc : inc K c = (D x)⁻¹) (he : inc K e = x / D x)
    {y ze z0 z1 z2 : K}
    (hy : y^2+y = constantCoeff b)
    (hz : ze^2+ze = constantCoeff b * (constantCoeff b+y) * constantCoeff c)
    (ha : z0^2+z0 = constantCoeff b * (constantCoeff c)^2)
    (hf : z1^2+z1 = constantCoeff b * constantCoeff c * constantCoeff e)
    (hg : z2^2+z2 = constantCoeff b * (constantCoeff e)^2) :
    Nonempty (Regular x y ze z0 z1 z2) := by
  obtain ⟨Y,hY,rY⟩ := lift_as hy
  obtain ⟨E,hE,rE⟩ := lift_as (c:=b*(b+Y)*c) (r:=ze) (by simpa [rY] using hz)
  obtain ⟨A,hA,rA⟩ := lift_as (c:=b*c^2) (r:=z0) (by simpa using ha)
  obtain ⟨F,hF,rF⟩ := lift_as (c:=b*c*e) (r:=z1) (by simpa using hf)
  obtain ⟨G,hG,rG⟩ := lift_as (c:=b*e^2) (r:=z2) (by simpa using hg)
  have my := congrArg (inc K) hY
  have me := congrArg (inc K) hE
  have ma := congrArg (inc K) hA
  have mf := congrArg (inc K) hF
  have mg := congrArg (inc K) hG
  simp only [map_add,map_pow,map_mul,hb,hc,he] at my me ma mf mg
  refine ⟨⟨⟨D x * inc K Y,inc K E,inc K A,inc K F,inc K G,hd,?_,?_,?_,?_,?_⟩,
    Y,E,A,F,G,(mul_div_cancel_left₀ _ hd).symm,rfl,rfl,rfl,rfl,rY,rE,rA,rF,rG⟩⟩
  · rw [eq_div_iff hd] at my
    linear_combination D x * my - D x ^ 2 * twice (inc K Y)
  · unfold AS
    rw [me]
    field_simp
  · unfold AS
    rw [ma]
    field_simp
  · unfold AS
    rw [mf]
    field_simp
  · unfold AS
    rw [mg]
    field_simp

end
end UnitDistance.Ihara.Series
