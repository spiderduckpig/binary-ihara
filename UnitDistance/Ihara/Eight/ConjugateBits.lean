module

public import UnitDistance.Ihara.Three.Operators

@[expose] public section

/-!
# Bit tests near a divisible weight

The lower mask stays off until its next half-period, and the chosen
mask changes value on the next multiple. Every weight not divisible by
a given power of two has a lower set bit.
-/
namespace UnitDistance.Ihara.Eight
open UnitDistance.BinaryTower.Slope (bit bit_mul)
set_option autoImplicit false

theorem bit_div (j w : ℕ) : bit (2^j) w ↔ (w / 2^j)%2 = 1 := by
  have hp : 0 < 2^j := by positivity
  have he : w.testBit j = ((w / 2^j)%2 == 1) := by
    simp [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.one_and_eq_mod_two]
  unfold bit
  rw [Nat.and_two_pow,he]
  rcases Nat.mod_two_eq_zero_or_one (w / 2^j) with h|h <;> simp [h,hp.ne',hp.ne]

theorem lower_bit_off {j k W w : ℕ} (hj : j < k) (hW : 2^k ∣ W)
    (h₁ : W ≤ w) (h₂ : w < W + 2^j) : ¬ bit (2^j) w := by
  obtain ⟨m,hm⟩ := dvd_trans (pow_dvd_pow 2 (show j+1 ≤ k from hj)) hW
  rw [pow_succ,mul_assoc] at hm
  have hp : 0 < 2^j := by positivity
  rw [bit_div,show w = (w-W) + 2^j*(2*m) by rw [← hm];omega,
    Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (by omega : w-W < 2^j)]
  omega

theorem bit_toggle {k W : ℕ} (hW : 2^k ∣ W) :
    bit (2^k) (W + 2^k) ↔ ¬ bit (2^k) W := by
  obtain ⟨m,rfl⟩ := hW
  rw [← Nat.mul_succ,bit_mul,bit_mul]
  omega

theorem exists_lower_bit {k w : ℕ} (hn : ¬ 2^k ∣ w) :
    ∃ j < k, bit (2^j) w := by
  obtain ⟨j,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd
    (show w ≠ 0 by rintro rfl; exact hn (dvd_zero _))
  refine ⟨j,?_,(bit_mul _ _).mpr (Nat.odd_iff.mp hm)⟩
  by_contra! h
  exact hn (dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _)

end UnitDistance.Ihara.Eight
