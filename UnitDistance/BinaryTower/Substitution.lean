module

public import UnitDistance.BinaryTower.Taylor

@[expose] public section

/-!
# The exact multiplicative substitution identity

Write Q_a = (D_a P) P⁻¹. Instead of substituting one bivariate series
into another, differentiate the identity Q_a P = D_a P and multiply
on the right by the same inverse. The remaining products have two
strictly positive Taylor orders.
-/
namespace UnitDistance.BinaryTower.Slope
open PowerSeries Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable {R : Type*} [Ring R]

def flow (P : (PowerSeries R)ˣ) (a : ℕ) : PowerSeries R :=
  D a P.val * P.inv

def value (P : (PowerSeries R)ˣ) (a b : ℕ) := coeff b (flow P a)

theorem flow_zero (P : (PowerSeries R)ˣ) : flow P 0 = 1 := by
  rw [flow,D_zero,P.val_inv]

theorem flow_right (P : (PowerSeries R)ˣ) (a : ℕ) :
    flow P a * P.val = D a P.val := by rw [flow,mul_assoc,P.inv_val,mul_one]

theorem differentiate (P : (PowerSeries R)ˣ) {a c ν : ℕ}
    (h : D c (D a P.val) = D ν P.val) :
    flow P ν - D c (flow P a) = ∑ i ∈ range c, D i (flow P a) * flow P (c-i) := by
  rw [← flow_right P a,D_mul] at h
  have he : flow P ν = ∑ ij ∈ antidiagonal c, D ij.1 (flow P a) * flow P ij.2 := by
    unfold flow
    rw [← h,sum_mul]
    exact sum_congr rfl fun ij _ => mul_assoc _ _ _
  rw [he,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,
    Nat.sub_self,flow_zero,mul_one,add_sub_cancel_right]

variable [CharP R 2]

theorem remainder (P : (PowerSeries R)ˣ) {a c ν : ℕ}
    (ha : 0 < a) (h : D c (D a P.val) = D ν P.val)
    (b : ℕ) (T : AddSubgroup R)
    (hm : ∀ i < c, ∀ y z, y+z=b → value P a y * value P (c-i) z ∈ T) :
    value P ν b - (if bit c b then value P a b else 0) ∈ T := by
  have he := congrArg (coeff b) (differentiate P h)
  rw [map_sub,map_sum,D_bit] at he
  unfold value
  rw [he]
  refine T.sum_mem (fun i hi => ?_)
  rw [coeff_mul]
  apply T.sum_mem
  intro p hp
  rw [D_bit]
  split
  · exact hm i (mem_range.mp hi) p.1 p.2 (mem_antidiagonal.mp hp)
  · rw [zero_mul]
    exact T.zero_mem

theorem substitute (P : (PowerSeries R)ˣ) {a c b : ℕ}
    (ha : 0 < a) (T : AddSubgroup R)
    (hm : ∀ i < c, ∀ y z, y+z=b → value P a y * value P (c-i) z ∈ T)
    (hc : c &&& a = 0) :
    value P (a+c) b - (if bit c b then value P a b else 0) ∈ T :=
  remainder P ha (D_disjoint hc P.val) b T hm

theorem substitute_self (P : (PowerSeries R)ˣ) {a b : ℕ}
    (ha : 0 < a) (T : AddSubgroup R)
    (hm : ∀ i < a, ∀ y z, y+z=b → value P a y * value P (a-i) z ∈ T) :
    value P a b - (if bit a b then value P a b else 0) ∈ T :=
  remainder P ha (D_idem a P.val) b T hm

end
end UnitDistance.BinaryTower.Slope
