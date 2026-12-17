module

public import UnitDistance.BinaryTower.StripJetCoefficient

/-! The diagonal square relations have no mixed quadratic term. Both
linear readings and ordered mixed quadratic readings descend. -/

@[expose] public section

namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Module Finset
noncomputable section

namespace Reading
variable {d : ℕ} {C : Cut} {H : ℕ}
local notation "I" => Fin (d+2)

theorem orbit_first (i : I) (s : ℕ) :
    coefficient [i] (orbit H X s) = if i = idx d s then 1 else 0 := by
  have hc : coefficient [] (clock (X : I → Free I)) = 1 := by
    rw [clock,map_add,read_one,read_X]; simp
  rw [orbit,(product _ _).2.1,(product _ _).2.1,(product _ _).1,read_pow hc,
    read_pow (read_pow hc _),read_X,read_X]
  simp

theorem orbit_square (i j : I) (h : i ≠ j) (s : ℕ) :
    coefficient [i,j] (orbit H X s * orbit H X s) = 0 := by
  have hz : coefficient [] (orbit H (X : I → Free I) s) = 0 :=
    LinearMap.mem_ker.mp ((coefficient_zero (n:=1) (by simp))
      ((orb_weight X H).letters s))
  rw [(product _ _).2.2,hz,orbit_first,orbit_first]
  split_ifs <;> simp_all

variable (d C H)

theorem linear_ideal (l : List I) (h : l.length < 2) :
    ideal (constraints d C 2 H) ≤ LinearMap.ker (coefficient l) :=
  (ideal_bound _ (all_quad d C H (by decide : 0 < 2))).trans (coefficient_zero h)

variable (hc : C.firstBound = true)
include hc

theorem mixed_relation (i j : I) (h : i ≠ j) {z : Free I} (hz : z ∈ constraints d C 2 H) :
    coefficient [i,j] z = 0 := by
  have ht : level X 3 ≤ LinearMap.ker (coefficient [i,j]) := coefficient_zero (by simp)
  rcases hz with hz | ⟨s,a,m,hl,rfl⟩
  · exact ht hz
  by_cases hw : 3 ≤ weight a m
  · exact ht ((down X hw) (scale_depth (orb_weight X H) s hl))
  obtain ⟨rfl,rfl⟩ := only_square hc hl (lt_of_not_ge hw)
  have hh := LinearMap.mem_ker.mp (ht (atScale_square (orb_weight X H) s 2))
  rw [map_sub,orbit_square i j h,sub_zero] at hh
  exact hh

theorem mixed_ideal (i j : I) (h : i ≠ j) :
    ideal (constraints d C 2 H) ≤ LinearMap.ker (coefficient [i,j]) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,z,b,hz,rfl⟩
  have ha := in_ideal _ hz
  have h₀ : coefficient [] z = 0 := linear_ideal d C H [] (by simp) ha
  have h₁ : coefficient [i] z = 0 := linear_ideal d C H [i] (by simp) ha
  have h₂ : coefficient [j] z = 0 := linear_ideal d C H [j] (by simp) ha
  change coefficient [i,j] (a*z*b) = 0
  rw [(product _ _).2.2,(product _ _).2.2,(product _ _).2.1,
    (product _ _).1,mixed_relation d C H hc i j h hz,h₀,h₁,h₂]
  simp

omit hc in
noncomputable def first (i : I) : D d C 2 H →ₗ[k] k :=
  (descend_linear _ _ (linear_ideal d C H [i] (by simp))).choose

omit hc in
theorem first_read (i : I) (x : Free I) :
    first d C H i (project _ x) = coefficient [i] x :=
  (descend_linear _ _ (linear_ideal d C H [i] (by simp))).choose_spec x

omit hc in
noncomputable def constant : D d C 2 H →ₗ[k] k :=
  (descend_linear _ _ (linear_ideal d C H [] (by simp))).choose

omit hc in
theorem constant_read (x : Free I) :
    constant d C H (project _ x) = coefficient [] x :=
  (descend_linear _ _ (linear_ideal d C H [] (by simp))).choose_spec x

noncomputable def mixed (i j : I) (h : i ≠ j) : D d C 2 H →ₗ[k] k :=
  (descend_linear _ _ (mixed_ideal d C H hc i j h)).choose

theorem mixed_read (i j : I) (h : i ≠ j) (x : Free I) :
    mixed d C H hc i j h (project _ x) = coefficient [i,j] x :=
  (descend_linear _ _ (mixed_ideal d C H hc i j h)).choose_spec x

end Reading

end
end UnitDistance.BinaryTower.Presentation.Cycling
