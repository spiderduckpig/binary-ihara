module

public import UnitDistance.Ihara.SeedDegree
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

/-!
# Bounding the degree by five separable quadratics

We adjoin roots of the original equations. Their coefficients are already
in the appropriate preceding field. The degree lower bound uses the last
translated generator and applies to any field containing it.
-/
namespace UnitDistance.Ihara.Seed
open Polynomial Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {F K : Type} [Field F] [Field K] [Algebra F K]

structure Bound (L : IntermediateField F K) (n : ℕ) : Prop where
  finite : FiniteDimensional F L
  sep : Algebra.IsSeparable F L
  le : finrank F L ≤ n

variable [CharP K 2]

theorem quadratic (l c : F) (hl : l ≠ 0) {y : K}
    (hy : y^2 = algebraMap F K c + algebraMap F K l * y) :
    Bound (IntermediateField.adjoin F ({y} : Set K)) 2 := by
  let p : F[X] := C (1:F)*X^2 + C l * X + C c
  have hp : p.natDegree = 2 := natDegree_quadratic one_ne_zero
  have hp0 : p ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hp
    contradiction
  have htwo : (2:F) = 0 := by
    apply (algebraMap F K).injective
    rw [← one_add_one_eq_two,map_add,map_one,map_zero,Code.twice]
  have hp' : derivative p = C l := by
    simp [p,derivative_X_pow,htwo]
    simpa only [map_add,map_one,map_zero] using congrArg (C : F →+* F[X])
      (one_add_one_eq_two.trans htwo)
  have hpsep : p.Separable := by
    rw [separable_def',hp']
    refine ⟨0,C l⁻¹,?_⟩
    rw [zero_mul,zero_add,← map_mul,inv_mul_cancel₀ hl,map_one]
  have hpy : aeval y p = 0 := by
    simp only [p,map_add,map_mul,map_pow,aeval_X,aeval_C,map_one,one_mul]
    rw [hy,add_assoc (algebraMap F K c),Code.twice,add_zero,Code.twice]
  have hi : IsIntegral F y := (show IsAlgebraic F y from ⟨p,hp0,hpy⟩).isIntegral
  have hs : IsSeparable F y := hpsep.of_dvd (minpoly.dvd F y hpy)
  refine ⟨IntermediateField.adjoin.finiteDimensional hi,
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F K).mpr hs,?_⟩
  rw [IntermediateField.adjoin.finrank hi]
  exact (natDegree_le_of_dvd (minpoly.dvd F y hpy) hp0).trans_eq hp

def enlarge (L : IntermediateField F K) (y : K) : IntermediateField F K :=
  L ⊔ IntermediateField.adjoin F {y}

theorem le_enlarge (L : IntermediateField F K) (y : K) : L ≤ enlarge L y :=
  le_sup_left

theorem mem_enlarge (L : IntermediateField F K) (y : K) : y ∈ enlarge L y :=
  (show IntermediateField.adjoin F {y} ≤ enlarge L y from le_sup_right)
    (IntermediateField.mem_adjoin_simple_self _ _)

theorem Bound.extend {L : IntermediateField F K} {n : ℕ} (h : Bound L n)
    {l c y : K} (hl : l ∈ L) (hc : c ∈ L) (hl0 : l ≠ 0) (hy : y^2 = c + l*y) :
    Bound (enlarge L y) (n*2) := by
  have hq := quadratic (K:=K) (⟨l,hl⟩ : L) ⟨c,hc⟩
    (fun h' => hl0 (congrArg (fun z : L => (z:K)) h')) (y:=y) hy
  letI := h.finite
  letI := h.sep
  letI := hq.finite
  letI := hq.sep
  let T := IntermediateField.adjoin L ({y} : Set K)
  unfold enlarge
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup]
  refine ⟨FiniteDimensional.trans F L T,Algebra.IsSeparable.trans F L T,?_⟩
  change finrank F T ≤ n*2
  rw [← Module.finrank_mul_finrank F L T]
  exact Nat.mul_le_mul h.le hq.le

section
variable [Algebra k K] {x : K}

theorem rational_x (x : K) : x ∈ rational x :=
  IntermediateField.mem_adjoin_simple_self k x

theorem rational_D (x : K) : D x ∈ rational x :=
  add_mem (add_mem (pow_mem (rational_x x) 3) (rational_x x)) (one_mem _)

theorem rational_B (x : K) : B x ∈ rational x :=
  add_mem (pow_mem (rational_x x) 2) (rational_x x)

theorem contains_rational (L : IntermediateField (rational x) K) {z : K}
    (hz : z ∈ rational x) : z ∈ L :=
  L.algebraMap_mem ⟨z,hz⟩

theorem Bound.asStep {L : IntermediateField (rational x) K} {n : ℕ}
    (h : Bound L n) {z f : K} (hd : D x ≠ 0) (hf : f ∈ L) (hz : AS x z f) :
    Bound (enlarge L z) (n*2) := by
  have he : z^2+z = B x * f / D x^3 := by
    rw [eq_div_iff (pow_ne_zero 3 hd),mul_comm]
    exact hz
  apply h.extend (one_mem L)
    (div_mem (mul_mem (contains_rational L (rational_B x)) hf)
      (pow_mem (contains_rational L (rational_D x)) 3)) one_ne_zero
  rw [← he,one_mul,add_assoc,Code.twice,add_zero]

namespace Roots
variable (a : Roots x)

def L1 : IntermediateField (rational x) K := IntermediateField.adjoin (rational x) {a.w}
def L2 := enlarge a.L1 a.ze
def L3 := enlarge a.L2 a.z0
def L4 := enlarge a.L3 a.z1
def baseField := enlarge a.L4 a.z2

theorem w_mem : a.w ∈ a.L1 := IntermediateField.mem_adjoin_simple_self _ _

theorem bound1 : Bound a.L1 2 := by
  let l : rational x := ⟨D x,rational_D x⟩
  let c : rational x := ⟨D x*B x,mul_mem (rational_D x) (rational_B x)⟩
  exact quadratic l c (fun h => a.hd (congrArg (fun z : rational x => (z:K)) h)) a.hw

theorem bound2 : Bound a.L2 4 :=
  a.bound1.asStep a.hd (add_mem (contains_rational a.L1 (rational_B x)) a.w_mem) a.he

theorem bound3 : Bound a.L3 8 :=
  a.bound2.asStep a.hd (one_mem _) a.h0

theorem bound4 : Bound a.L4 16 :=
  a.bound3.asStep a.hd (contains_rational a.L3 (rational_x x)) a.h1

theorem bound : Bound a.baseField 32 :=
  a.bound4.asStep a.hd (pow_mem (contains_rational a.L4 (rational_x x)) 2) a.h2

end Roots
end
end
end UnitDistance.Ihara.Seed
