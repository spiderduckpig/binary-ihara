module

public import UnitDistance.BinaryTower.PoleOrder
public import UnitDistance.BinaryTower.Unroll

@[expose] public section

/-! The concrete least-bit operation used by the coefficient certificates. -/
namespace UnitDistance.BinaryTower.Slope
open Trace.Raw
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem low_odd {m : ℕ} (hm : m%2=1) : low m = 1 := by
  have he : m = Nat.bit true (m/2) := by unfold Nat.bit; simp; omega
  have hf : m-1 = Nat.bit false (m/2) := by unfold Nat.bit; simp; omega
  unfold low
  rw [hf,he]
  rw [(trim true (m/2)).2,Nat.xor_bit,Nat.land_bit]
  simp [Nat.bit]

theorem low_even {m : ℕ} (hm : 0 < m) : low (2*m) = 2*low m := by
  have he : 2*m = Nat.bit false m := by simp [Nat.bit]
  have hf : 2*m-1 = Nat.bit true (m-1) := by simp [Nat.bit]; omega
  unfold low
  rw [hf,he,Nat.xor_bit,Nat.land_bit]
  simp [Nat.bit]

theorem low_mul (i : ℕ) {m : ℕ} (hm : m%2=1) : low (2^i*m) = 2^i := by
  induction i with
  | zero => simpa using low_odd hm
  | succ i ih =>
    rw [pow_succ',mul_assoc,low_even (mul_pos (by positivity) (by omega)),ih]

theorem low_bit {b : ℕ} (hb : 0 < b) : bit (low b) b ∧ ∃ i, low b = 2^i := by
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hb.ne'
  rw [low_mul k (Nat.odd_iff.mp hm)]
  exact ⟨(bit_mul k m).mpr (Nat.odd_iff.mp hm),k,rfl⟩

theorem ones_pos {b : ℕ} (hb : 0 < b) : 0 < ones b := by
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hb.ne'
  have he := ones_block k 0 m (by positivity)
  rw [zero_add] at he
  rw [he,ones_step m,Nat.odd_iff.mp hm]
  omega

theorem ones_power (i : ℕ) : ones (2^i) = 1 := by
  have hh := ones_block i 0 1 (by positivity)
  rw [zero_add,mul_one] at hh
  rw [hh]
  decide +kernel

theorem ones_aux (n : ℕ) :
    ∀ x y c, n=x+y+c → ones n ≤ ones x + ones y + c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y c he
    by_cases hz : n = 0
    · simp [ones,hz]
    have hh := ih (n/2) (by omega) (x/2) (y/2) ((x%2+y%2+c)/2) (by omega)
    rw [ones_step n,ones_step x,ones_step y]
    omega

theorem ones_add (x y : ℕ) : ones (x+y) ≤ ones x + ones y :=
  ones_aux _ x y 0 rfl

theorem bit_le {a b : ℕ} (h : bit a b) : a ≤ b :=
  h ▸ (show b &&& a ≤ b from Nat.and_le_left)

end UnitDistance.BinaryTower.Slope
