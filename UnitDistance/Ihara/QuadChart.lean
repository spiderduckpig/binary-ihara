module

public import UnitDistance.Ihara.ChartGenus
public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.Algebra.Polynomial.Monic

@[expose] public section

/-!
# Quadratic descent of the two chart lattices

The affine basis follows from the unit difference of conjugates. On the
reciprocal chart one can descend the trace and norm together. In particular
no formula for a global lift of a local adjustment is needed.
-/
namespace UnitDistance.Ihara.Chart
open Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {R E : Type} [CommRing R] [Field E] [Algebra R E]

theorem trace_norm {x y : E} (ht : IsIntegral R (x+y)) (hn : IsIntegral R (x*y)) :
    IsIntegral R x := by
  let D := integralClosure R E
  let t : D := ⟨x+y,(mem_integralClosure_iff _ _).mpr ht⟩
  let n : D := ⟨x*y,(mem_integralClosure_iff _ _).mpr hn⟩
  apply isIntegral_trans (A:=D)
  refine ⟨X^2 - (C t * X - C n),monic_X_pow_sub ?_,?_⟩
  · exact (degree_sub_le _ _).trans_lt (max_lt
      ((degree_C_mul_X_le _).trans_lt (by norm_num))
      (degree_C_le.trans_lt (by norm_num)))
  · change aeval x (X^2 - (C t * X - C n)) = 0
    simp only [map_sub,map_pow,map_mul,aeval_X,aeval_C]
    change x^2 - ((x+y)*x - x*y) = 0
    ring

theorem affine_coordinates (σ : E ≃ₐ[R] E) {a b y : E}
    (ha : σ a = a) (hb : σ b = b) (hy : σ y = y+1) (hi : IsIntegral R y) :
    IsIntegral R (a+b*y) ↔ IsIntegral R a ∧ IsIntegral R b := by
  constructor
  · intro h
    have h' := h.map σ
    have hdiff : σ (a+b*y) - (a+b*y) = b := by
      rw [map_add,map_mul,ha,hb,hy]
      ring
    have hb' := h'.sub h
    rw [hdiff] at hb'
    exact ⟨by simpa using h.sub (hb'.mul hi),hb'⟩
  · exact fun h => h.left.add (h.right.mul hi)

/-- S is the ring on the overlap. V is the intersection of the integral
lattices at the marked branches. Closure of the branch list under conjugation
handles a split pair as well as a single nonsplit field. -/
theorem reciprocal (S V : Subring E) (σ : E ≃ₐ[R] E)
    (hs : ∀ z ∈ S, σ z ∈ S)
    (hv : ∀ z ∈ S, z ∈ V → σ z ∈ V)
    (base : ∀ z ∈ S, σ z = z → z ∈ V → IsIntegral R z)
    {x : E} (hx : x ∈ S) (hx' : σ (σ x) = x) (h : x ∈ V) :
    IsIntegral R x := by
  apply trace_norm (y:=σ x)
  · exact base _ (S.add_mem hx (hs x hx)) (by rw [map_add,hx',add_comm])
      (V.add_mem h (hv x hx h))
  · exact base _ (S.mul_mem hx (hs x hx)) (by rw [map_mul,hx',mul_comm])
      (V.mul_mem h (hv x hx h))

theorem local_le_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (ν : Valuation E Γ) (h : ∀ r : R, ν (algebraMap R E r) ≤ 1)
    {x : E} (hx : IsIntegral R x) : ν x ≤ 1 := by
  let f : R →+* ν.integer := (algebraMap R E).codRestrict _ h
  letI : Algebra R ν.integer := f.toAlgebra
  letI : IsScalarTower R ν.integer E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (Valuation.integer.integers ν).isIntegral_iff_v_le_one.mp hx.tower_top

end
end UnitDistance.Ihara.Chart
