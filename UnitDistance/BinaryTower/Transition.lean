module

public import UnitDistance.BinaryTower.Inflate

@[expose] public section

/-! The transition from the normalized series to the shifted series.
At even weights 2b the coefficients have filtration at least popcount(b-1)+2.
This controls all sufficiently divisible weights at once. -/
namespace UnitDistance.BinaryTower.Slope
open PowerSeries Finset
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
variable {R : Type*} [Ring R]

def transition (x : ℕ → R) := series x * (inflateUnit (series (advance x)))⁻¹

theorem transition_mul (x : ℕ → R) :
    (transition x).val * inflate (series (advance x)).val = (series x).val := by
  change (transition x).val * (inflateUnit (series (advance x))).val = _
  rw [← Units.val_mul,transition,inv_mul_cancel_right]

theorem transition_zero (x : ℕ → R) : coeff 0 (transition x).val = 1 := by
  have h := congrArg (coeff 0) (transition_mul x)
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,pc_coeff,pc_zero] at h
  have he : coeff 0 (inflate (series (advance x)).val) = 1 := by
    rw [inflate,coeff_mk]
    simp [pc_coeff,pc_zero]
  simpa [he] using h

theorem transition_sum (x : ℕ → R) (b : ℕ) :
    pc x (2*b) = ∑ i ∈ range (b+1), coeff (2*i) (transition x).val * pc (advance x) (b-i) := by
  have h := congrArg (coeff (2*b)) (transition_mul x)
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,pc_coeff] at h
  rw [← h,sum_range_succ,sum_range_succ,pair_range,Nat.sub_self,Nat.sub_self]
  have he : coeff 0 (inflate (series (advance x)).val) = 1 := by
    rw [inflate,coeff_mk]
    simp [pc_coeff,pc_zero]
  rw [he,pc_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [← Nat.mul_sub_left_distrib,inflate_even,pc_coeff,inflate_odd _
    (show (2*b-(2*i+1))%2=1 by omega),mul_zero,add_zero]

variable {x : ℕ → R} {W : ℕ → AddSubgroup R}

theorem Weights.transition_even (g : Weights W x) (b : ℕ) (hb : 0 < b) :
    coeff (2*b) (transition x).val ∈ W (extra b) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    have hp := (g.scale b).1
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    rw [transition_sum x (n+1),sum_range_succ,Nat.sub_self,pc_zero,mul_one,
      sum_range_succ',mul_zero,transition_zero,one_mul,Nat.sub_zero] at hp
    have hm : (∑ i ∈ range n, coeff (2*(i+1)) (transition x).val *
        pc (advance x) (n+1-(i+1))) ∈ W (extra (n+1)) := by
      apply AddSubgroup.sum_mem
      intro i hi
      have := mem_range.mp hi
      have ht := extra_add (j:=n+1-(i+1)) (by omega : 0 < i+1)
      rw [Nat.add_sub_of_le (by omega : i+1 ≤ n+1)] at ht
      exact g.anti ht (g.mul (ih _ (by omega) (by omega)) (g.next.both _).1)
    rw [add_right_comm,add_sub_cancel_right] at hp
    have h := (W _).sub_mem hp hm
    rwa [add_sub_cancel_left] at h

theorem Weights.transition_vanish (g : Weights W x) {L : ℕ} (hn : W (L+1) = ⊥)
    {b : ℕ} (hb : 0 < b) (hd : 2^(L+1) ∣ b) :
    coeff b (transition x).val = 0 := by
  obtain ⟨m,rfl⟩ := hd
  rw [pow_succ',mul_assoc] at hb ⊢
  have hp : 0 < 2^L*m := by omega
  have ht := extra_high hp (dvd_mul_right _ _ : 2^L ∣ 2^L*m)
  have he := g.anti (by omega : L+1 ≤ extra (2^L*m)) (g.transition_even _ hp)
  rwa [hn,AddSubgroup.mem_bot] at he

end
end UnitDistance.BinaryTower.Slope
