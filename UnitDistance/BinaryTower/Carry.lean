module

public import UnitDistance.BinaryTower.Substitution

@[expose] public section

/-! A bound on the length of a carry through a string of zero digits. -/
namespace UnitDistance.BinaryTower.Slope
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem all_ones {n y z : ℕ} (h : 2^n ∣ y+z+1) : n ≤ ones y + ones z := by
  induction n generalizing y z with
  | zero => omega
  | succ n ih =>
    obtain ⟨m,hm⟩ := h
    rw [pow_succ,Nat.mul_right_comm] at hm
    have hu := ih (y:=y/2) (z:=z/2) ⟨m,by omega⟩
    rw [ones_step y,ones_step z]
    omega

theorem carry {k L y z : ℕ} (h : 2^(k+L) ∣ y+z) (ht : ones y + ones z ≤ L) :
    2^k ∣ y ∧ 2^k ∣ z := by
  induction k generalizing y z with
  | zero => simp
  | succ k ih =>
    obtain ⟨m,hm⟩ := h
    rw [Nat.succ_add,pow_succ,Nat.mul_right_comm] at hm
    rw [ones_step y,ones_step z] at ht
    have he : y%2=0 := by
      by_contra hu
      have := all_ones (n:=k+L) (y:=y/2) (z:=z/2) ⟨m,by omega⟩
      omega
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ih (y:=y/2) (z:=z/2) ⟨m,by omega⟩ (by omega)
    rw [pow_succ]
    exact ⟨⟨u,by rw [Nat.mul_right_comm]; omega⟩,⟨v,by rw [Nat.mul_right_comm]; omega⟩⟩

theorem clear_smaller {n c : ℕ} (h : c < 2^n) : c &&& 2^n = 0 := by
  simp [Nat.and_two_pow,Nat.testBit_eq_false_of_lt h]

theorem clear_distinct {x y : ℕ} (h : x ≠ y) : 2^x &&& 2^y = 0 := by
  rcases lt_or_gt_of_ne h with h|h
  · exact clear_smaller (Nat.pow_lt_pow_right (by decide) h)
  · rw [Nat.and_comm]; exact clear_smaller (Nat.pow_lt_pow_right (by decide) h)

end UnitDistance.BinaryTower.Slope
