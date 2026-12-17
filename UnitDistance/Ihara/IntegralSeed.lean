module

public import UnitDistance.Ihara.CubicSystem

@[expose] public section

/-!
# The five integral equations over a complete local ring

In a complete ring of characteristic two we may prescribe the last
coordinate s in the ideal of definition. When s is nonzero in a domain
the cubic cannot vanish identically.
-/

namespace UnitDistance.Ihara
open Code Adic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {R S : Type} [CommRing R] [CommRing S]

theorem Code.eval_map (f : R →+* S) (x : R) (n : ℕ) : f (eval x n) = eval (f x) n := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    rw [eval_bit,eval_bit,map_add,map_mul,ih]
    cases b <;> simp

namespace Seed

def P₁ (x w : R) := pair (eval x) w
def P₂ (x w u : R) := pair (P₁ x w) u
def P₃ (x w u v : R) := pair (P₂ x w u) v
def P₄ (x w u v r : R) := pair (P₃ x w u v) r

structure Integral (x w u v r s : R) : Prop where
  hw : w^2 = D x * B x + D x * w
  hu : u^2 = P₁ x w c1 + D x * u
  hv : v^2 = P₂ x w u c2 + D x * v
  hr : r^2 = P₃ x w u v c3 + w * r
  hs : s^2 = P₄ x w u v r c4 + u * s

namespace Integral
variable {x w u v r s : R} (h : Integral x w u v r s)

include h in
theorem map (f : R →+* S) : Integral (f x) (f w) (f u) (f v) (f r) (f s) := by
  constructor
  · simpa only [D,B,map_pow,map_mul,map_add,map_one] using congrArg f h.hw
  · simpa only [P₁,pair,D,eval_map,map_pow,map_mul,map_add,map_one] using congrArg f h.hu
  · simpa only [P₂,P₁,pair,D,eval_map,map_pow,map_mul,map_add,map_one] using congrArg f h.hv
  · simpa only [P₃,P₂,P₁,pair,eval_map,map_pow,map_mul,map_add] using congrArg f h.hr
  · simpa only [P₄,P₃,P₂,P₁,pair,eval_map,map_pow,map_mul,map_add] using congrArg f h.hs

variable [CharP R 2] [IsDomain R]
include h

theorem cubic_nonzero (hs : s ≠ 0) : D x ≠ 0 := by
  intro he
  have hw : w = 0 := by simpa [he] using h.hw
  have hu : u = 0 := by
    have hb : P₁ x w c1 = 0 := by
      simp only [P₁,pair,hw,mul_zero,add_zero]
      exact CubicLift.div_zero he div1
    simpa [hb,he] using h.hu
  have hv : v = 0 := by
    have hb : P₂ x w u c2 = 0 := by
      simp only [P₂,P₁,pair,hw,hu,mul_zero,add_zero]
      exact CubicLift.div_zero he div2
    simpa [hb,he] using h.hv
  have hr : r = 0 := by
    have hb : P₃ x w u v c3 = 0 := by
      simp only [P₃,P₂,P₁,pair,hw,hu,hv,mul_zero,add_zero]
      exact CubicLift.div_zero he div3
    have hr := h.hr
    rw [hb,hw] at hr
    simpa using hr
  have hb : P₄ x w u v r c4 = 0 := by
    simp only [P₄,P₃,P₂,P₁,pair,hw,hu,hv,hr,mul_zero,add_zero]
    exact CubicLift.div_zero he div4
  have he' := h.hs
  rw [hb,hu] at he'
  exact hs (by simpa using he')

theorem multipliers (hs : s ≠ 0) (hb : B x ≠ 0) : w ≠ 0 ∧ u ≠ 0 := by
  have hd := h.cubic_nonzero hs
  have hw : w ≠ 0 := by
    intro he
    have he' : D x * B x = 0 := by simpa [he] using h.hw.symm
    exact mul_ne_zero hd hb he'
  refine ⟨hw,?_⟩
  intro hu
  have hf : P₁ x w c1 = D x * B x + B x * w := by
    simp only [P₁,pair,c1,evalDB,evalB]
  have h0 : D x * B x + B x * w = 0 := by simpa [hu,hf] using h.hu.symm
  have he : (D x + w)*B x = 0 := by rw [add_mul,mul_comm w,h0]
  have hdw : D x = w := add_right_cancel
    (((mul_eq_zero.mp he).resolve_right hb).trans (twice w).symm)
  have hcontra := h.hw
  rw [← hdw,pow_two] at hcontra
  exact mul_ne_zero hd hb (add_right_cancel (hcontra.symm.trans (zero_add _).symm))

end Integral

namespace CubicLift

variable [CharP R 2] {I : Ideal R} [IsAdicComplete I R]

theorem integral_solution {a s : R} (ha : D a = 0) (hs : s ∈ I) :
    ∃ x w u v r, Integral x w u v r s ∧ x-a ∈ I ∧ D x ∈ I ∧ IsUnit (B x) ∧
      w ∈ I ∧ u ∈ I ∧ v ∈ I ∧ r ∈ I := by
  obtain ⟨y,hy,h⟩ := (system ha hs).solve
  let x := center a y
  have hnear : Near I 1 x a := by rw [Near.one]; simpa [x,center] using hy 0
  have hd : Near I 1 (D x) (D a) := ((hnear.pow 3).add hnear).add (Near.refl _)
  rw [ha] at hd
  have hb : IsUnit (B x) := by
    rw [← evalB]
    exact (hnear.code _).unit (is_unit ha unit0)
  refine ⟨x,y 1,y 2,y 3,y 4,?_,Near.one.mp hnear,Near.small.mp hd,hb,
    hy 1,hy 2,hy 3,hy 4⟩
  refine ⟨?_,h 1,h 2,h 3,h 4⟩
  have h0 : y 1 ^ 2 = 0 + H a x * B x * y 0 + D x * y 1 := h 0
  have he : D x = H a x * y 0 := factor ha (y 0)
  rw [zero_add,mul_right_comm (H a x),← he] at h0
  exact h0

end CubicLift
end Seed
end
end UnitDistance.Ihara
