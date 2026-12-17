module

public import UnitDistance.Ihara.IntegralSeed
public import UnitDistance.Ihara.SeedOrder

@[expose] public section

/-!
# Recovering the original Artin–Schreier generators

A solution of the integral system with nonzero s and nonzero B(x) yields
roots of the original equations. The division used to recover each root
preserves the last generator exactly.
-/
namespace UnitDistance.Ihara.Seed
open Code
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K : Type} [Field K] [CharP K 2]

theorem inverse_change {C : Type} {o : Ops C} {e : C → K} (he : Sound o e)
    {d l f n c : C} (hc : check o d l f n c) {y : K}
    (hd : e d ≠ 0) (hl : e l ≠ 0) (hy : y^2 = e c + e l*y) :
    ∃ z : K, (e d)^3*(z^2+z) = e f ∧ translate (e d) (e l) z (e n) = y := by
  let z := (y-e n/(e d)^2) / e l
  have hz : translate (e d) (e l) z (e n) = y := by
    rw [translate,show e l * z = y-e n/(e d)^2 from mul_div_cancel₀ _ hl,
      sub_add_cancel]
  refine ⟨z,?_,hz⟩
  have ht := translate_spec (e d) (e l) z (e n) hd
  rw [hz] at ht
  unfold check at hc
  have h := congrArg e hc
  simp only [he.add,he.mul] at h
  have hk : y^2 + e l*y = e c := by rw [hy,add_assoc,twice,add_zero]
  have he' : e d * (e l)^2 * ((e d)^3*(z^2+z)) + (e n)^2 + (e d)^2*e l*e n =
      e d * (e l)^2 * e f + (e n)^2 + (e d)^2*e l*e n := by
    calc
      _ = ((e d)^2*e l*z+e n)^2 + (e d)^2*e l*((e d)^2*e l*z+e n) := by
        rw [add_pow_char (p:=2)]
        ring
      _ = (e d)^4 * (y^2 + e l*y) := by rw [← ht]; ring
      _ = _ := by rw [hk]; convert h using 1 <;> ring
  exact mul_left_cancel₀ (mul_ne_zero hd (pow_ne_zero 2 hl))
    (add_right_cancel (add_right_cancel he'))

namespace Integral
variable {x w u v r s : K} (h : Integral x w u v r s)
include h

theorem recover (hs : s ≠ 0) (hb : B x ≠ 0) :
    ∃ a : Roots x, a.w = w ∧ a.u = u ∧ a.v = v ∧ a.r = r ∧ a.s = s := by
  have hd := h.cubic_nonzero hs
  obtain ⟨hw,hu⟩ := h.multipliers hs hb
  have h1 : Sound o1 (P₁ x w) := by
    apply (base_sound x).quad l0 c0
    simpa only [c0,l0,evalDB,evalD] using h.hw
  have h1d : P₁ x w d1 = D x := by simp [P₁,d1,pair,evalD]
  have h1l : P₁ x w l1 = D x := h1d
  have h1f : P₁ x w f1 = B x * (B x+w) := by
    simp only [P₁,f1,pair,evalB,eval20,mul_add]
  have h1y : u^2 = P₁ x w c1 + P₁ x w l1*u := h1l.symm ▸ h.hu
  obtain ⟨ze,he,heu⟩ := inverse_change h1 check1 (by rwa [h1d]) (by rwa [h1l]) h1y
  rw [h1d,h1f] at he
  rw [h1d,h1l] at heu
  have h2 : Sound o2 (P₂ x w u) := h1.quad _ _ h1y
  have h2d : P₂ x w u d2 = D x := by simp [P₂,P₁,d2,pair,evalD]
  have h2l : P₂ x w u l2 = D x := h2d
  have h2f : P₂ x w u f2 = B x * 1 := by simp [P₂,P₁,f2,pair,evalB]
  have h2y : v^2 = P₂ x w u c2 + P₂ x w u l2*v := h2l.symm ▸ h.hv
  obtain ⟨z0,h0,h0v⟩ := inverse_change h2 check2 (by rwa [h2d]) (by rwa [h2l]) h2y
  rw [h2d,h2f] at h0
  rw [h2d,h2l] at h0v
  have h3 : Sound o3 (P₃ x w u v) := h2.quad _ _ h2y
  have h3d : P₃ x w u v d3 = D x := by simp [P₃,P₂,P₁,d3,pair,evalD]
  have h3l : P₃ x w u v l3 = w := by simp [P₃,P₂,P₁,l3,pair]
  have h3f : P₃ x w u v f3 = B x * x := by simp [P₃,P₂,P₁,f3,pair,eval12]
  have h3y : r^2 = P₃ x w u v c3 + P₃ x w u v l3*r := by rw [h3l]; exact h.hr
  obtain ⟨z1,h1',h1r⟩ := inverse_change h3 check3 (by rwa [h3d]) (by rwa [h3l]) h3y
  rw [h3d,h3f] at h1'
  rw [h3d,h3l] at h1r
  have h4 : Sound o4 (P₄ x w u v r) := h3.quad _ _ h3y
  have h4d : P₄ x w u v r d4 = D x := by simp [P₄,P₃,P₂,P₁,d4,pair,evalD]
  have h4l : P₄ x w u v r l4 = u := by simp [P₄,P₃,P₂,P₁,l4,pair]
  have h4f : P₄ x w u v r f4 = B x * x^2 := by simp [P₄,P₃,P₂,P₁,f4,pair,eval24]
  have h4y : s^2 = P₄ x w u v r c4 + P₄ x w u v r l4*s := by rw [h4l]; exact h.hs
  obtain ⟨z2,h2',h2s⟩ := inverse_change h4 check4 (by rwa [h4d]) (by rwa [h4l]) h4y
  rw [h4d,h4f] at h2'
  rw [h4d,h4l] at h2s
  let a : Roots x := ⟨w,ze,z0,z1,z2,hd,h.hw,he,h0,h1',h2'⟩
  have he1 : a.e1 = P₁ x w := rfl
  have hu' : a.u = u := heu
  have he2 : a.e2 = P₂ x w u := by rw [Roots.e2,hu',he1]; rfl
  have hv' : a.v = v := by rw [Roots.v,he2]; exact h0v
  have he3 : a.e3 = P₃ x w u v := by rw [Roots.e3,hv',he2]; rfl
  have hr' : a.r = r := by rw [Roots.r,he3]; exact h1r
  have he4 : a.e4 = P₄ x w u v r := by rw [Roots.e4,hr',he3]; rfl
  have hs' : a.s = s := by rw [Roots.s,he4,hu']; exact h2s
  exact ⟨a,rfl,hu',hv',hr',hs'⟩

end Integral

theorem cubic_chart {R : Type} [CommRing R] [CharP R 2] {I : Ideal R}
    [IsAdicComplete I R] (f : R →+* K)
    {a s : R} (ha : D a = 0) (hs : s ∈ I) (hs' : f s ≠ 0) :
    ∃ x : R, x-a ∈ I ∧ D x ∈ I ∧ ∃ b : Roots (f x), b.s = f s := by
  obtain ⟨x,w,u,v,r,h,hx,hd,hb,_⟩ := CubicLift.integral_solution ha hs
  have hb' : B (f x) ≠ 0 := by simpa [B] using (hb.map f).ne_zero
  obtain ⟨b,_,_,_,_,he⟩ := (h.map f).recover hs' hb'
  exact ⟨x,hx,hd,b,he⟩

end
end UnitDistance.Ihara.Seed
