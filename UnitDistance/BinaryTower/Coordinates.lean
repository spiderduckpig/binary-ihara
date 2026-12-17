module

public import UnitDistance.BinaryTower.LinearTransition
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Scalar coordinates of the formal solution

Each scalar coordinate is the square of the corresponding shifted
coordinate plus polynomial multiples of squares of lower coordinates.
-/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open PowerSeries Finset
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
abbrev k := ZMod 2

theorem square (F : PowerSeries k) : F^2 = inflate F := by
  ext n
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let f (i : ℕ) := coeff i F * coeff (n-i) F
  have ho : ∑ i ∈ range (n+1), (f i - if i = n-i then f i else 0) = 0 := by
    refine sum_involution (fun i _ => n-i) ?_ ?_ ?_ ?_
    · intro i hi
      have ht := mem_range.mp hi
      have he : f (n-i) = f i := by
        unfold f; rw [Nat.sub_sub_self (by omega),mul_comm]
      rw [he,Nat.sub_sub_self (by omega)]
      split_ifs <;> first | exact twice _ | omega
    · intro i hi hn he
      apply hn
      rw [ite_eq_left he.symm,sub_self]
    · intro i hi; rw [mem_range]; omega
    · intro i hi; exact Nat.sub_sub_self (by have := mem_range.mp hi; omega)
  rw [sum_sub_distrib,sub_eq_zero] at ho
  change (∑ i ∈ range (n+1), f i) = _
  rw [ho,inflate,coeff_mk]
  by_cases hn : n%2=0
  · rw [ite_eq_left hn,sum_eq_single_of_mem (n/2) (mem_range.mpr (by omega))]
    · rw [ite_eq_left (by omega : n/2 = n-n/2)]
      unfold f
      rw [show n-n/2=n/2 by omega]
      exact (by decide +kernel : ∀ a : k, a*a=a) _
    · intro i hi hne; exact ite_eq_right (by omega)
  rw [ite_eq_right hn]
  exact sum_eq_zero (fun i hi => ite_eq_right (by omega))

variable {R : Type*} [Ring R] (x : ℕ → R) (f : R →+ k)

def scalar : PowerSeries k := PowerSeries.mk (fun b => f (pc x b))

def left (f : R →+ k) (a : R) : R →+ k where
  toFun b := f (a*b)
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]

theorem left_one : left f 1 = f := by ext; simp [left]

theorem scalar_inflate (n : ℕ) :
    coeff n ((scalar x f)^2) = f (coeff n (inflate (series x).val)) := by
  rw [square,inflate,inflate,coeff_mk,coeff_mk,scalar,coeff_mk,pc_coeff]
  split <;> simp

def part (i : ℕ) : PowerSeries k :=
  X^i * (scalar (advance x) (left f (coeff i (transition x).val)))^2

theorem part_coeff (i n : ℕ) (h : i ≤ n) :
    coeff n (part x f i) =
      f (coeff i (transition x).val * coeff (n-i) (inflate (series (advance x)).val)) := by
  rw [part,coeff_X_pow_mul',ite_eq_left h,scalar_inflate]
  rfl

theorem finite_sum {D : ℕ} (hd : ∀ i, D < i → coeff i (transition x).val = 0) :
    scalar x f = ∑ i ∈ range (D+1), part x f i := by
  ext n
  rw [map_sum,scalar,coeff_mk,← pc_coeff,← transition_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_sum]
  apply sum_congr_of_eq_on_inter
  · intro i hi hj
    rw [mem_range] at hj
    dsimp only
    rw [hd i (by omega),zero_mul,map_zero]
  · intro i hi hj
    rw [mem_range] at hj
    rw [part,coeff_X_pow_mul',ite_eq_right (by omega)]
  · intro i hi hj
    exact (part_coeff x f i n (Nat.le_of_lt_succ (mem_range.mp hi))).symm

theorem linear_step {D : ℕ} (hd : ∀ i, D < i → coeff i (transition x).val = 0) :
    scalar x f - (scalar (advance x) f)^2 = ∑ i ∈ range D, part x f (i+1) := by
  rw [finite_sum x f hd,sum_range_succ']
  have he : part x f 0 = (scalar (advance x) f)^2 := by
    rw [part,transition_zero,left_one,pow_zero,one_mul]
  rw [he,add_sub_cancel_right]

end
end UnitDistance.BinaryTower.Slope.Coordinates
