module

public import UnitDistance.BinaryTower.Anchors

@[expose] public section

/-!
# The outer commutator of a normalized Taylor coefficient

For an odd weight the leading term of the normalized series is the
weight-one letter times the preceding even coefficient. In the
multiplicative Taylor quotient the right inverse contributes a second
term. Their difference is the outer commutator. The proof uses the
actual one-sided recursion and does not assume independence of letters.
-/

namespace UnitDistance.Ihara.Wild
open UnitDistance.BinaryTower Slope Slope.Weights Trace.Raw Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

theorem odd_ones (b : ℕ) : ones (2*b+1) = ones b + 1 := by
  rw [ones_step,show (2*b+1)/2=b by omega,show (2*b+1)%2=1 by omega,add_comm]

theorem strict_ones {n : ℕ} (hn : 1 < n) : ones n < n := by
  have h := ones_aux (n/2) 0 0 (n/2) (by omega)
  rw [show ones 0=0 by decide +kernel] at h
  rw [ones_step]
  omega

theorem odd_bit (a b : ℕ) : bit (2*a) (2*b+1) ↔ bit (2*a) (2*b) := by
  rw [bit_double,show 2*a = Nat.bit false a by simp [Nat.bit],
    show 2*b+1 = Nat.bit true b by simp [Nat.bit]]
  unfold bit
  rw [Nat.land_bit]
  simp [Nat.bit]

variable {R : Type*} [Ring R] [CharP R 2] {W : ℕ → AddSubgroup R} {x : ℕ → R}
    (g : Weights W x)
include g

theorem odd_pc (b : ℕ) : pc x (2*b+1) - x 0 * pc x (2*b) ∈ W (ones b+2) := by
  have hp : pc x 1 = x 0 := pc_power x 0
  by_cases hb : b = 0
  · rw [hb,mul_zero,zero_add,hp,pc_zero,mul_one,sub_self]
    exact AddSubgroup.zero_mem _
  have h1 : low (2*b+1) = 1 := low_odd (by omega)
  rw [pc_pos x (by omega : 0 < 2*b+1),h1,ite_eq_right (by omega : 2*b+1 ≠ 1),resto]
  have hu : x 0 * pc x (2*b) = ∑ i ∈ range (2*b+1),
      if i=1 then x 0 * pc x (2*b) else 0 := by
    rw [sum_ite_eq',ite_eq_left (mem_range.mpr (by omega : 1 < 2*b+1))]
  rw [hu,← sum_sub_distrib]
  apply AddSubgroup.sum_mem
  intro i hi
  have hi' := mem_range.mp hi
  by_cases he : i=1
  · rw [he,ite_eq_left rfl,qc_diag x (by decide : 0 < 1),hp,Nat.add_sub_cancel,
      sub_self]
    exact AddSubgroup.zero_mem _
  rw [ite_eq_right he,sub_zero]
  by_cases hz : i=0
  · rw [hz,qc_zero,zero_mul]; exact AddSubgroup.zero_mem _
  have ht := g.support (by decide : 0 < 1) i 1 (by decide) le_rfl
  rw [qc_value _ (by decide : 0 < 1),need,Nat.div_one,Nat.sub_add_cancel (by omega : 1 ≤ i)] at ht
  have hs := ones_add i (2*b+1-i)
  rw [Nat.add_sub_of_le (by omega : i ≤ 2*b+1),odd_ones] at hs
  have := strict_ones (by omega : 1 < i)
  exact g.anti (by omega : ones b+2 ≤ i+ones (2*b+1-i))
    (g.mul ht (g.both _).1)

private theorem odd_step {a b i : ℕ} (hi : i < b)
    (ih : qc x (2*a) (2*i+1) - (x 0 * qc x (2*a) (2*i) - qc x (2*a) (2*i) * x 0)
      ∈ W (ones i+2)) :
    qc x (2*a) (2*i) * pc x (2*b+1-2*i) +
      qc x (2*a) (2*i+1) * pc x (2*b+1-(2*i+1)) -
      x 0 * (qc x (2*a) (2*i) * pc x (2*b-2*i) +
        qc x (2*a) (2*i+1) * pc x (2*b-(2*i+1))) ∈ W (ones b+2) := by
  have hs := ones_add i (b-i)
  rw [Nat.add_sub_of_le hi.le] at hs
  have hp := (g.both (2*i)).2 (2*a)
  have hq := (g.both (2*(b-i))).1
  rw [doubling_ones] at hp hq
  have A := g.anti (by omega : ones b+2 ≤ ones i + (ones (b-i)+2))
    (g.mul hp (odd_pc g (b-i)))
  have B := g.anti (by omega : ones b+2 ≤ ones i + 2 + ones (b-i)) (g.mul ih hq)
  have h₁ := (g.both (2*i+1)).2 (2*a)
  have h₂ := (g.both (2*(b-i-1)+1)).1
  rw [odd_ones] at h₁ h₂
  have hs' := ones_add i (b-i-1)
  rw [show i+(b-i-1)=b-1 by omega] at hs'
  have ht := ones_add (b-1) 1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b),show ones 1=1 by decide +kernel] at ht
  have C := g.anti (by omega : ones b+2 ≤ 1+(ones i+1+(ones (b-i-1)+1)))
    (g.mul (g.letters 0) (g.mul h₁ h₂))
  rw [show 2*b+1-2*i=2*(b-i)+1 by omega,show 2*b+1-(2*i+1)=2*(b-i) by omega,
    show 2*b-(2*i+1)=2*(b-i-1)+1 by omega,← Nat.mul_sub_left_distrib]
  convert (W _).sub_mem ((W _).add_mem A B) C using 1
  simp only [mul_add,mul_sub,sub_mul,mul_assoc]
  abel

theorem odd_qc (a b : ℕ) (ha : 0 < a) :
    qc x (2*a) (2*b+1) - (x 0 * qc x (2*a) (2*b) - qc x (2*a) (2*b) * x 0)
      ∈ W (ones b+2) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hb : b=0
    · subst b
      rw [mul_zero,qc_zero,mul_zero,zero_mul,sub_zero,sub_zero,zero_add]
      rw [qc_lt x (by omega : 1 < 2*a)]
      exact AddSubgroup.zero_mem _
    have hsum :
        ∑ i ∈ range (2*b), qc x (2*a) i * pc x (2*b+1-i) -
          x 0 * resto x (2*a) (2*b) ∈ W (ones b+2) := by
      rw [resto,pair_range,pair_range,mul_sum,← sum_sub_distrib]
      exact AddSubgroup.sum_mem _ (fun i hi =>
        odd_step g (mem_range.mp hi) (ih i (mem_range.mp hi)))
    have hmain : (if bit (2*a) (2*b+1) then pc x (2*b+1) else 0) -
        x 0 * (if bit (2*a) (2*b) then pc x (2*b) else 0) ∈ W (ones b+2) := by
      simp only [odd_bit]
      split
      · exact odd_pc g b
      rw [mul_zero,sub_zero]
      exact AddSubgroup.zero_mem _
    have hp : pc x 1 = x 0 := pc_power x 0
    rw [qc_pos x (2*a) (by omega : 0 < 2*b+1),resto,sum_range_succ,
      show 2*b+1-2*b=1 by omega,hp]
    have he (u v w t : R) : u+(v+w)-(t-w) = u+v-t := by
      have := twice w
      calc
        _ = (u+v-t)+(w+w) := by abel
        _ = _ := by rw [this,add_zero]
    rw [he,qc_pos x (2*a) (by omega : 0 < 2*b),mul_add]
    simpa only [sub_eq_add_neg,neg_add,add_assoc,add_left_comm,add_comm] using
      (W _).add_mem hmain hsum

end
end UnitDistance.Ihara.Wild
