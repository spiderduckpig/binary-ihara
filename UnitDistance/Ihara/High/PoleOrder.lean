module

public import UnitDistance.Ihara.High.Window
public import UnitDistance.BinaryTower.PoleOrder

@[expose] public section

/-!
# A uniform bound on the pole orders of the one-sided Taylor series

At weights below the divisibility threshold, the least set bit is bounded.
The finite support in the corresponding Taylor order therefore costs a
bounded additive term. Doubling the previous allowance pays for both
factors in any nonlinear term. The resulting constant is independent of
the Taylor order.
-/
namespace UnitDistance.Ihara.High
open UnitDistance.BinaryTower.Slope (value flow_zero threshold)
open PowerSeries
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable {R : Type*} [Ring R] [CharP R 2] {C : Cut} {P : (PowerSeries R)ˣ}
    {W : ℕ → AddSubgroup R} {K L : ℕ}

def slack (C : Cut) (K L : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*slack C K L n + (C.a+C.b)*threshold K L + C.b*(L*threshold K L)

theorem Window.high_zero (h : Window C P W K L) {a b : ℕ}
    (ha : 0 < a) (hd : threshold K L ∣ b) (hs : C.a*a < C.b*b) :
    value P a b = 0 := by
  have hh := h.high L a b ha hd hs
  rwa [h.nil,AddSubgroup.mem_bot] at hh

theorem Window.low (h : Window C P W K L) (n : ℕ) :
    ∀ a b, 0 < a → C.a*a+slack C K L n < C.b*b → value P a b ∈ W (n+1) := by
  induction n with
  | zero => exact fun a b ha _ => h.aug _ _ ha
  | succ n ih =>
    intro a b ha hs
    by_cases hd : threshold K L ∣ b
    · rw [h.high_zero ha hd (by omega)]
      exact AddSubgroup.zero_mem _
    have hn : b ≠ 0 := by rintro rfl; simp at hd
    obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
    have hk : 2^k < threshold K L := by
      by_cases ht : K+L*L ≤ k
      · exact (hd (dvd_mul_of_dvd_left (pow_dvd_pow 2 ht) m)).elim
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    rw [slack] at hs
    have h0 : value P (2^k) (2^k*m) = 0 := by
      apply h.finite
      by_contra! hl
      have := Nat.mul_le_mul_left C.b (hl.trans (Nat.mul_le_mul_left L hk.le))
      omega
    refine (QuotientAddGroup.eq_zero_iff _).mp (low_slice_zero (C:=C) (d:=2*slack C K L n)
      (moves_of_products (W (n+1+1)) ?_) (Nat.odd_iff.mp hm) hk ?_ ha (by omega))
    · intro u c hu hc ht i hi y z he
      exact h.gain (d:=slack C K L n) hu hi (by rw [he]; exact ht)
        (ih _ _ hu) (ih _ _ (by omega))
    · rw [h0,map_zero]

theorem Window.pole_bound (h : Window C P W K L) {a b : ℕ}
    (hs : C.a*a+slack C K L L < C.b*b) : value P a b = 0 := by
  by_cases ha : 0 < a
  · have hh := h.low L a b ha hs
    rwa [h.nil,AddSubgroup.mem_bot] at hh
  have hb : b ≠ 0 := by rintro rfl; simp at hs
  rw [show a = 0 by omega,value,flow_zero,coeff_one,ite_eq_right hb]

end
end UnitDistance.Ihara.High
