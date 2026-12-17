module

public import UnitDistance.BinaryTower.ScaleBits

@[expose] public section

/-! Shifting the base of the one-sided series changes the coefficients
only in the explicitly controlled degrees. -/
namespace UnitDistance.BinaryTower.Slope
open Trace.Raw Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable {R : Type*} [Ring R] {W : ℕ → AddSubgroup R} {x : ℕ → R}
namespace Weights

def Match (W : ℕ → AddSubgroup R) (x : ℕ → R) (b : ℕ) : Prop :=
  pc x (2*b) - pc (advance x) b ∈ W (extra b) ∧
  ∀ a, qc x (2*a) (2*b) - qc (advance x) a b ∈ W (extra b)

variable (g : Weights W x)
include g

theorem resto_scale {b : ℕ} (ih : ∀ i < b, Match W x i) (a : ℕ) :
    resto x (2*a) (2*b) - resto (advance x) a b ∈ W (extra b) := by
  rw [resto,resto,pair_range,← Finset.sum_sub_distrib]
  apply AddSubgroup.sum_mem
  intro i hi
  have hi' := mem_range.mp hi
  have ho := extra_odd (i:=2*i+1) (j:=2*b-(2*i+1)) (b:=b) (by omega) (by omega)
  have hm := g.anti ho (g.mul ((g.both (2*i+1)).2 (2*a)) (g.both (2*b-(2*i+1))).1)
  rw [add_sub_right_comm,← Nat.mul_sub_left_distrib]
  apply (W _).add_mem _ hm
  by_cases h : i = 0
  · rw [h,mul_zero,qc_zero,qc_zero,zero_mul,zero_mul,sub_zero]
    exact AddSubgroup.zero_mem _
  have he := g.estimate_product (a:=a) (i:=i) (j:=b-i) (by omega) (by omega)
    ((ih i hi').2 a) (ih (b-i) (by omega)).1
  rwa [Nat.add_sub_of_le hi'.le] at he

theorem scale (b : ℕ) : Match W x b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hb : 0 < b
    · have hd : 0 < 2*b := by omega
      have hm : pc x (2*b) - pc (advance x) b ∈ W (extra b) := by
        by_cases he : b=low b
        · obtain ⟨i,hi⟩ := (low_bit hb).2
          rw [he.trans hi,← pow_succ',pc_power,pc_power,advance,sub_self]
          exact AddSubgroup.zero_mem _
        rw [pc_pos x hd,pc_pos _ hb,low_even hb,ite_eq_right he,
          ite_eq_right (by omega : ¬ 2*b=2*low b)]
        exact g.resto_scale ih _
      refine ⟨hm,fun a => ?_⟩
      rw [qc_pos _ _ hd,qc_pos _ _ hb,add_sub_add_comm]
      simp only [bit_double]
      apply (W _).add_mem _ (g.resto_scale ih _)
      split
      · exact hm
      rw [sub_self]
      exact AddSubgroup.zero_mem _
    · simp [Match,show b=0 by omega,pc_zero,qc_zero]

def shiftLetters (x : ℕ → R) (j i : ℕ) := x (i+j)

omit g in
theorem shift_step (j : ℕ) : shiftLetters (advance x) j = shiftLetters x (j+1) := by
  funext i
  simp [shiftLetters,advance,add_assoc]

theorem shifted (j : ℕ) : Weights W (shiftLetters x j) :=
  ⟨g.unit,g.anti,g.mul,fun i => g.letters _⟩

theorem scale_many {b k : ℕ} (hb : 0 < b) (hk : 2^k ∣ b) (a j : ℕ) :
    qc x (2^j*a) (2^j*b) - qc (shiftLetters x j) a b ∈ W (k+2) := by
  induction j generalizing x with
  | zero => simp [show shiftLetters x 0 = x by rfl]
  | succ j ih =>
    have hn := extra_high (b:=2^j*b) (k:=k) (by positivity) (dvd_mul_of_dvd_right hk _)
    have h := (W (k+2)).add_mem (g.anti hn ((g.scale (2^j*b)).2 (2^j*a))) (ih g.next)
    rw [sub_add_sub_cancel,shift_step] at h
    rwa [pow_succ',mul_assoc,mul_assoc]

end Weights
end
end UnitDistance.BinaryTower.Slope
