module

public import UnitDistance.Ihara.Three.Labels
public import UnitDistance.Ihara.Three.RawOrderCoins
public import UnitDistance.Ihara.Wild.Odd

@[expose] public section

/-! In a sum divisible by R = 2^j, a positive part with cap R can meet
the binary weight bound only if it equals R. Either it carries across
that boundary or the capped count exceeds its binary weight. -/

namespace UnitDistance.Ihara.Three.Operators.Leading
open UnitDistance.BinaryTower Slope
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem strict_split {j y v : ℕ} (hy : 0 < y) (hne : y ≠ 2^j) (hd : 2^j ∣ y+v) :
    ones (y+v) + 1 ≤ High.weight j y + ones v := by
  have ht : 0 < 2^j := by positivity
  let r := y%2^j
  let s := v%2^j
  let a := y/2^j
  let b := v/2^j
  have hr : r < 2^j := Nat.mod_lt _ ht
  have hs : s < 2^j := Nat.mod_lt _ ht
  have h₁ : r + 2^j*a = y := Nat.mod_add_div _ _
  have h₂ : s + 2^j*b = v := Nat.mod_add_div _ _
  have h₃ := ones_block j r a hr
  have h₄ := ones_block j s b hs
  rw [h₁] at h₃
  rw [h₂] at h₄
  change ones (y+v) + 1 ≤ a + ones r + ones v
  by_cases h : r=0
  · have ha : 1 < a := by
      by_contra! ha
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with ha|ha
      · rw [h,ha,mul_zero] at h₁; omega
      · rw [h,ha,mul_one] at h₁; omega
    have := Wild.strict_ones ha
    have := ones_add y v
    omega
  have hmod : (r+s)%2^j = 0 := by
    unfold r s
    rw [← Nat.add_mod,Nat.mod_eq_zero_of_dvd hd]
  have hsum : r+s = 2^j := by
    by_cases hlt : r+s < 2^j
    · rw [Nat.mod_eq_of_lt hlt] at hmod
      omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  have he : y+v = 2^j*(a+b+1) := by
    rw [← h₁,← h₂,add_add_add_comm,hsum,Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.add_comm]
  rw [he,times_power_ones]
  have := ones_pos (show 0 < r by omega)
  have := ones_pos (show 0 < s by omega)
  have := ones_aux (a+b+1) a b 1 rfl
  have ha := ones_aux a 0 0 a (by omega)
  rw [show ones 0=0 by decide +kernel] at ha
  omega

theorem block (k r : ℕ) (h : r ≤ k+1) :
    2*2^k - 2^(k+1-r) = 2^(k+1-r)*(2^r-1) := by
  rw [Nat.mul_sub,Nat.mul_one,← pow_add,Nat.sub_add_cancel h,pow_succ']

theorem block_ones (k r : ℕ) (h : r ≤ k+1) :
    ones (2*2^k - 2^(k+1-r)) = r := by
  rw [block k r h,times_power_ones,ones_pred]

end UnitDistance.Ihara.Three.Operators.Leading
