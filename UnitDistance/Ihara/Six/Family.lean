module

public import UnitDistance.Ihara.Six.Interface
public import UnitDistance.Ihara.Six.Order
public import UnitDistance.Ihara.CubicDigits

@[expose] public section

/-!
# Local coordinates for one quadratic step

The integer n counts the required initial zero digits of the second
coefficient. For n positive the local generator may have been translated
by a Laurent series. This translation is never required to be global.
-/
namespace UnitDistance.Ihara.Six
open Seed Series Curve LaurentSeries Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

structure Family {R : Type} [Field R] (c : R⸨X⸩) where
  J : Type
  [finiteJ : Finite J]
  [nonempty : Nonempty J]
  N : Type
  [field : Field N]
  [char : CharP N 2]
  [base : Algebra k N]
  [finite : Finite N]
  n : ℕ
  shift : R⸨X⸩
  incl : R⸨X⸩ →+* N⸨X⸩
  z : J → N⸨X⸩
  equation : ∀ j, z j ^ 2 + z j = incl c
  above : ∀ a, val N (incl a) ≤ 1 ↔ val R a ≤ 1
  test : ∀ a b, (∀ j, val N (incl a + incl b*z j) ≤ 1) ↔
    val R (a+b*shift) ≤ 1 ∧ val R (b/(param R)^n) ≤ 1
  onto : ∀ w : J → N⸨X⸩, ∃ a b, ∀ j, val N (w j - (incl a + incl b * z j)) ≤ 1

attribute [instance] Family.finiteJ Family.nonempty Family.field Family.char
  Family.base Family.finite

namespace Family

section
variable {R : Type} [Field R] [CharP R 2] [Algebra k R] {c : R⸨X⸩} (q : Family c)

omit [CharP R 2] [Algebra k R] in
theorem bound {a b : R⸨X⸩} (h : ∀ j, val q.N (q.incl a + q.incl b*q.z j) ≤ 1) :
    val R b ≤ 1 := by
  have hb := ((q.test a b).mp h).2
  rw [map_div₀,map_pow,div_le_one₀ (pow_pos ((val R).pos_iff.mpr (param_ne R)) _)] at hb
  exact hb.trans (pow_le_one₀ zero_le (param_small R).le)

omit [CharP R 2] [Algebra k R] in
theorem norm {a b : R⸨X⸩} (h : ∀ j, val q.N (q.incl a + q.incl b*q.z j) ≤ 1) :
    val R (a^2+a*b+b^2*c) ≤ 1 := by
  obtain ⟨j⟩ := q.nonempty
  apply (q.above _).mp
  have he : q.incl (a^2+a*b+b^2*c) =
      (q.incl a + q.incl b*q.z j) * ((q.incl a + q.incl b*q.z j)+q.incl b) := by
    rw [map_add,map_add,map_mul,map_mul,map_pow,map_pow,← q.equation]
    linear_combination -(q.incl a*q.incl b) * Code.twice (q.z j)
  rw [he,map_mul]
  exact (mul_le_of_le_one_right zero_le
    ((val q.N).map_add_le (h j) ((q.above _).mpr (q.bound h)))).trans (h j)

theorem jets :
    ∃ m : R⸨X⸩ →ₗ[k] (Fin q.n → R),
      (∀ r, ∃ z, val R z ≤ 1 ∧ m z = r) ∧
      (∀ z, val R (z / param R ^ q.n) ≤ 1 ↔ m z = 0 ∧ val R z ≤ 1) := by
  let S := (⊤ : IntermediateField R⸨X⸩ R⸨X⸩)
  have h : Coords (LinearMap.id : R⸨X⸩ →ₗ[k] R⸨X⸩) S := by
    exact ⟨fun _ _ h => h,Set.range_eq_univ.mpr (fun x => ⟨x,rfl⟩)⟩
  exact jet_obstruction h (p:=param R) (fun x => grid x) (by trivial)
    ((val R).pos_iff.mpr (param_ne R)) (param_small R)
    (fun r => ⟨inc R (PowerSeries.C r),_,rfl,PowerSeries.constantCoeff_C _⟩) _
    (map_pow _ _ _)

end

section Lift
variable {K : Type} [Field K] {f : K} {s : Slot K} (q : Family (s.loc f)) (u : Quad f)

def embedding (j : q.J) : u.L →+* q.N⸨X⸩ :=
  (u.extend (q.incl.comp s.loc) (q.z j) (q.equation j)).choose

def up (j : q.J) : Slot u.L where
  R := q.N
  loc := q.embedding u j

theorem scalar (j : q.J) (x : K) :
    (q.up u j).loc (u.ι x) = q.incl (s.loc x) :=
  (u.extend (q.incl.comp s.loc) (q.z j) (q.equation j)).choose_spec.1 x

theorem root (j : q.J) : (q.up u j).loc u.y = q.z j :=
  (u.extend (q.incl.comp s.loc) (q.z j) (q.equation j)).choose_spec.2

theorem pair (j : q.J) (a b : K) :
    (q.up u j).loc (u.row (a,b)) =
      q.incl (s.loc a) + q.incl (s.loc b)*q.z j := by
  rw [u.pair,map_add,map_mul,q.scalar,q.scalar,q.root]
  rfl

theorem pole {t : K} (h : s.P.Pole t) (j : q.J) :
    (q.up u j).P.Pole (u.ι t) := by
  apply Series.pole
  rw [q.scalar]
  exact lt_of_not_ge (fun he => h.large.not_ge ((q.above _).mp he))

end Lift

end Family

end
end UnitDistance.Ihara.Six
