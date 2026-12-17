module

public import UnitDistance.BinaryTower.Series
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# Coefficients of the multiplicative Taylor cocycle

The summand is the product of the two Lucas indicators for
binom(a+e,a) and binom(a,c-e). For a power of two, all the terms
except the end term vanish if c is smaller or an even multiple.
If c = a the sole survivor is instead the initial term.
-/
namespace UnitDistance.BinaryTower.Slope
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

def bit (a b : ℕ) : Prop := b &&& a = a
instance (a b : ℕ) : Decidable (bit a b) := inferInstanceAs (Decidable (b &&& a = a))

theorem bit_mul (i m : ℕ) : bit (2^i) (2^i*m) ↔ m%2 = 1 := by
  have hp : 0 < 2^i := by positivity
  have he : (2^i*m).testBit i = (m%2 == 1) := by
    simp [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ hp,
      Nat.and_comm,Nat.one_and_eq_mod_two]
  unfold bit
  rw [Nat.and_two_pow,he]
  rcases Nat.mod_two_eq_zero_or_one m with h|h <;> simp [h,hp.ne',hp.ne]

theorem clear_mul (i m : ℕ) : (2^i*m) &&& 2^i = 0 ↔ m%2 = 0 := by
  have hp : 0 < 2^i := by positivity
  have he : (2^i*m).testBit i = (m%2 == 1) := by
    simp [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ hp,
      Nat.and_comm,Nat.one_and_eq_mod_two]
  rw [Nat.and_two_pow,he]
  rcases Nat.mod_two_eq_zero_or_one m with h|h <;> simp [h,hp.ne']

theorem subset_pow {i e : ℕ} (h : bit e (2^i)) : e = 0 ∨ e = 2^i := by
  rw [bit,Nat.two_pow_and] at h
  cases he : e.testBit i <;> simp [he] at h <;> omega

variable {V : Type*} [AddCommMonoid V]

def lhs (Q : ℕ → V) (a c : ℕ) :=
  ∑ e ∈ range (c+1), if e &&& a = 0 ∧ bit (c-e) a then Q (a+e) else 0

theorem smaller (Q : ℕ → V) (i c : ℕ) (hc : c < 2^i) :
    lhs Q (2^i) c = Q (2^i+c) := by
  unfold lhs
  rw [sum_eq_single_of_mem c (mem_range.mpr (Nat.lt_succ_self _))]
  · simp [bit,Nat.and_two_pow,Nat.testBit_eq_false_of_lt hc]
  · intro e he hne
    apply if_neg
    intro h
    have := subset_pow h.2
    rw [mem_range] at he
    omega

theorem multiple (Q : ℕ → V) (i k : ℕ) (hk : k%2=0) :
    lhs Q (2^i) (2^i*k) = Q (2^i+2^i*k) := by
  unfold lhs
  rw [sum_eq_single_of_mem (2^i*k) (mem_range.mpr (Nat.lt_succ_self _))]
  · simp [(clear_mul i k).mpr hk,bit]
  · intro e he hne
    apply if_neg
    rintro ⟨hem,hb⟩
    rw [mem_range] at he
    have ha : 0 < 2^i := by positivity
    rcases subset_pow hb with hh|hh
    · omega
    have hx : e = 2^i*(k-1) := by rw [Nat.mul_sub,Nat.mul_one]; omega
    have hpos : k ≠ 0 := by rintro rfl; simp at hh; omega
    rw [hx,clear_mul] at hem
    omega

theorem diagonal (Q : ℕ → V) (i : ℕ) :
    lhs Q (2^i) (2^i) = Q (2^i) := by
  unfold lhs
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp [bit]
  · intro e he hne
    apply if_neg
    rintro ⟨hem,hb⟩
    rw [mem_range] at he
    have h := subset_pow hb
    have hx : e = 2^i := by omega
    rw [hx,Nat.and_self] at hem
    exact (by positivity : 0 < 2^i).ne' hem

end UnitDistance.BinaryTower.Slope
