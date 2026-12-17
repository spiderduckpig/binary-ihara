module

public import UnitDistance.BinaryTower.Canonical

@[expose] public section

/-! Binary support and filtration of the normalized coefficients. -/
namespace UnitDistance.BinaryTower.Slope
open Trace.Raw Finset PowerSeries
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

variable {R : Type*} [Ring R] {W : ℕ → AddSubgroup R} {x : ℕ → R}

structure Weights (W : ℕ → AddSubgroup R) (x : ℕ → R) : Prop where
  unit : (1:R) ∈ W 0
  anti : Antitone W
  mul : ∀ {i j u v}, u ∈ W i → v ∈ W j → u*v ∈ W (i+j)
  letters : ∀ i, x i ∈ W 1

theorem qc_lt (x : ℕ → R) {a b : ℕ} (h : b < a) : qc x a b = 0 := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hb : 0 < b
    · rw [qc_pos x a hb,ite_eq_right (fun hh => h.not_ge (bit_le hh)),zero_add,resto]
      exact sum_eq_zero fun i hi => by
        have hh := mem_range.mp hi
        rw [ih i hh (hh.trans h),zero_mul]
    rw [show b=0 by omega,qc_zero]

theorem qc_diag (x : ℕ → R) {a : ℕ} (ha : 0 < a) : qc x a a = pc x a := by
  rw [qc_pos x a ha,ite_eq_left (show bit a a from Nat.and_self _),resto]
  have h : ∑ i ∈ range a, qc x a i * pc x (a-i) = 0 := sum_eq_zero fun i hi => by
    rw [qc_lt x (mem_range.mp hi),zero_mul]
  rw [h,add_zero]

theorem pc_power (x : ℕ → R) (i : ℕ) : pc x (2^i) = x i := by
  have h := low_mul i (m:=1) (by decide)
  rw [mul_one] at h
  rw [pc_pos x (by positivity),ite_eq_left h.symm,Nat.log2_two_pow]

namespace Weights
variable (g : Weights W x)
include g

theorem both (b : ℕ) : pc x b ∈ W (ones b) ∧ ∀ a, qc x a b ∈ W (ones b) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hb : 0 < b
    · have hw (a : ℕ) : resto x a b ∈ W (ones b) := by
        apply AddSubgroup.sum_mem
        intro i hi
        have hh := mem_range.mp hi
        by_cases he : i=0
        · rw [he,qc_zero,zero_mul]
          exact AddSubgroup.zero_mem _
        have ht := ones_add i (b-i)
        rw [Nat.add_sub_of_le hh.le] at ht
        exact g.anti ht (g.mul ((ih i hh).2 a) (ih (b-i) (by omega)).1)
      have hp : pc x b ∈ W (ones b) := by
        by_cases he : b = low b
        · obtain ⟨i,hi⟩ := (low_bit hb).2
          rw [he.trans hi,pc_power,ones_power]
          exact g.letters _
        rw [pc_pos x hb,ite_eq_right he]
        exact hw _
      refine ⟨hp,fun a => ?_⟩
      rw [qc_pos x a hb]
      split
      · exact (W _).add_mem hp (hw _)
      · rw [zero_add]; exact hw _
    · rw [show b=0 by omega,pc_zero,show ones 0 = 0 by decide +kernel]
      exact ⟨g.unit,fun a => by rw [qc_zero]; exact AddSubgroup.zero_mem _⟩

theorem aug (a b : ℕ) : qc x a b ∈ W 1 := by
  by_cases hb : 0 < b
  · exact g.anti (ones_pos hb) ((g.both b).2 a)
  rw [show b=0 by omega,qc_zero]
  exact AddSubgroup.zero_mem _

variable [CharP R 2]

theorem digits (a b : ℕ) : value (series x) a b ∈ W (ones b) := by
  by_cases ha : 0 < a
  · rw [qc_value x ha]
    exact (g.both b).2 a
  rw [show a=0 by omega,value,flow_zero,coeff_one]
  split
  next h => rw [h,show ones 0=0 by decide +kernel]; exact g.unit
  next => exact AddSubgroup.zero_mem _

end Weights
end
end UnitDistance.BinaryTower.Slope
