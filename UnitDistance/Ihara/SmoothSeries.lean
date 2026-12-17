module

public import UnitDistance.Ihara.SmoothLift

@[expose] public section

/-!
# Series above the smooth finite fibers and infinity
-/
namespace UnitDistance.Ihara.Series
open PowerSeries LaurentSeries Seed Code
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] [CharP K 2]

def shifted (a : K) : K⟦X⟧ := C a + X

@[simp] theorem shifted_at (a : K) : constantCoeff (shifted a) = a := by simp [shifted]

theorem shifted_transc [Finite K] (a : K) :
    Transcendental (ZMod 2) (inc K (shifted a)) := by
  intro h
  letI : Algebra (ZMod 2) K := ZMod.algebra K 2
  let f : K →ₐ[ZMod 2] K⸨X⸩ := {
    (inc K).comp C with
    commutes' := fun r => by
      have ht : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide +kernel
      rcases ht r with rfl|rfl <;> simp }
  have ha : IsAlgebraic (ZMod 2) (inc K (C a)) :=
    (Algebra.IsAlgebraic.isAlgebraic (R:=ZMod 2) a).algHom f
  rw [shifted,map_add] at h
  have ht := h.sub ha
  rw [add_sub_cancel_left] at ht
  exact transcendental_small (val K) (param_ne K) (param_small K) ht

theorem smooth_finite {r : Row K} (h : r.Valid) :
    Nonempty (Regular (inc K (shifted r.x)) (r.w/D r.x) r.ze r.z0 r.z1 r.z2) := by
  let x := shifted r.x
  have hD : constantCoeff (D x) = D r.x := by simp [D,x]
  have hB : constantCoeff (B x) = B r.x := by simp [B,x]
  have hd := h.1
  have hs := h
  unfold Row.Valid AS at hs
  have hu : constantCoeff (D x) ≠ 0 := hD ▸ hd
  have di : inc K (D x) = D (inc K x) := by simp [D]
  have bi : inc K (B x) = B (inc K x) := by simp [B]
  have hd' : D (inc K x) ≠ 0 := by
    rw [← di]
    intro he
    have hz := inc_inj (he.trans (map_zero _).symm)
    exact hu (by rw [hz,map_zero])
  apply lift_five hd' (B x*(D x)⁻¹) (D x)⁻¹ (x*(D x)⁻¹)
  · rw [map_mul,inc_inv hu,bi,di,div_eq_mul_inv]
  · rw [inc_inv hu,di]
  · rw [map_mul,inc_inv hu,di,div_eq_mul_inv]
  all_goals simp only [map_mul,constantCoeff_inv,hD,hB,show constantCoeff x = r.x from shifted_at _]
  · field_simp
    linear_combination h.2.1 + D r.x * twice r.w
  · field_simp
    <;> linear_combination hs.2.2.1
  · field_simp
    <;> linear_combination hs.2.2.2.1
  · field_simp
    <;> linear_combination hs.2.2.2.2.1
  · field_simp
    <;> linear_combination hs.2.2.2.2.2

theorem infinity_transc (K : Type) [Field K] [CharP K 2] :
    Transcendental (ZMod 2) (param K)⁻¹ := by
  intro h
  have hu := h.inv
  rw [inv_inv] at hu
  exact transcendental_small (val K) (param_ne K) (param_small K) hu

theorem smooth_infinity (i : Five) :
    Nonempty (Regular (param K)⁻¹ (digit K i.1) (digit K i.2.1)
      (digit K i.2.2.1) (digit K i.2.2.2.1) (digit K i.2.2.2.2)) := by
  let u := (X : K⟦X⟧)
  let d := 1+u^2+u^3
  have hd : constantCoeff d = 1 := by simp [d,u]
  have hne : constantCoeff d ≠ 0 := by rw [hd]; exact one_ne_zero
  have hm : inc K d = D (param K)⁻¹ * (param K)^3 := by
    have h := param_ne K
    simp only [d,u,map_add,map_pow,map_one,D,← show param K = inc K X from rfl]
    field_simp
    <;> ring
  have hp := param_ne K
  have hd' := D_ne_zero (infinity_transc K)
  have hv (j : Bool) : digit K j ^ 2 + digit K j = 0 := by
    cases j <;> simp [digit,twice]
  apply lift_five hd' (u*(1+u)*d⁻¹) (u^3*d⁻¹) (u^2*d⁻¹)
  · rw [map_mul,inc_inv hne,hm,map_mul,map_add,map_one]
    change param K * (1+param K) * _ = _
    unfold B
    field_simp
    <;> ring
  · rw [map_mul,inc_inv hne,hm,map_pow]
    change param K ^ 3 * _ = _
    field_simp
  · rw [map_mul,inc_inv hne,hm,map_pow]
    change param K ^ 2 * _ = _
    field_simp
  all_goals simp [u,hv]

end
end UnitDistance.Ihara.Series
