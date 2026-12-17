module

public import UnitDistance.Ihara.High.Anchors
public import UnitDistance.BinaryTower.FusionDigits

@[expose] public section

/-!
# The exact slope bound on a product

The fourth equation requires one more bit of divisibility than the square
equation. A carry through L zero bits needs at least L+1 bits in the two
summands. This saves the extra bit, so we can use the original product,
normalization scale and merged alphabet.
-/
namespace UnitDistance.Ihara.High.Fusion
open UnitDistance.BinaryTower (ones ones_step)
open UnitDistance.BinaryTower.Slope (Weights value series flow_zero carry all_ones times_power_ones)
open PowerSeries Finset

export UnitDistance.BinaryTower.Slope.Fusion
  (separate separated commute_flow product flow_product value_product far
   entry source entry_sum entry_zero entry_pieces entry_digits preserves first digits)

set_option autoImplicit false
noncomputable section

variable {R : Type*} [Ring R] [CharP R 2]
    {W : ℕ → AddSubgroup R} {x y : ℕ → R} {C : Cut} {L : ℕ}

/-- With at most L input bits, both summands have zero bits through position k. -/
theorem carry_succ {k L y z : ℕ} (h : 2^(k+L) ∣ y+z) (ht : ones y + ones z ≤ L) :
    2^(k+1) ∣ y ∧ 2^(k+1) ∣ z := by
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := carry h ht
  rw [pow_add,← mul_add] at h
  have hd := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^k) h
  rw [times_power_ones,times_power_ones,ones_step u,ones_step v] at ht
  suffices he : 2 ∣ u ∧ 2 ∣ v by
    rw [pow_succ]
    exact ⟨mul_dvd_mul_left _ he.1,mul_dvd_mul_left _ he.2⟩
  cases L with
  | zero => omega
  | succ L =>
    obtain ⟨m,hm⟩ := hd
    rw [pow_succ,Nat.mul_right_comm] at hm
    by_cases he : u%2 = 0
    · omega
    have := all_ones (n:=L) (y:=u/2) (z:=v/2) ⟨m,by omega⟩
    omega

theorem high (hx : Anchors C x L) (gx : Weights W x) (hn : W (L+1) = ⊥)
    {a b : ℕ} (hd : 2^(L+2+L*L) ∣ b) (hs : C.a*a < C.b*b) :
    value (series x) a b = 0 := by
  by_cases ha : 0 < a
  · have h := (hx.window gx hn).high L a b ha hd hs
    rwa [hn,AddSubgroup.mem_bot] at h
  have hb : b ≠ 0 := by intro h; rw [h,mul_zero] at hs; omega
  rw [show a=0 by omega,value,flow_zero,coeff_one,ite_eq_right hb]

theorem high_product (h : separate x y) (hx : Anchors C x L) (hy : Anchors C y L)
    (gx : Weights W x) (gy : Weights W y) (hn : W (L+1) = ⊥) {a b : ℕ}
    (hd : 2^far L ∣ b) (hs : C.a*a < C.b*b) :
    value (product x y) a b = 0 := by
  rw [value_product h]
  apply sum_eq_zero
  intro ij hij
  apply sum_eq_zero
  intro pq hpq
  have ha := mem_antidiagonal.mp hij
  have hb := mem_antidiagonal.mp hpq
  by_cases ht : ones pq.1 + ones pq.2 ≤ L
  · rw [← hb] at hd
    obtain ⟨h₁,h₂⟩ := carry_succ (k:=L+1+L*L) hd ht
    rw [show L+1+L*L+1 = L+2+L*L by omega] at h₁ h₂
    by_cases hi : C.a*ij.1 < C.b*pq.1
    · rw [high hx gx hn h₁ hi,zero_mul]
    have hj : C.a*ij.2 < C.b*pq.2 := by
      rw [← ha,← hb,mul_add,mul_add] at hs
      omega
    rw [high hy gy hn h₂ hj,mul_zero]
  have hu := gx.anti (show L+1 ≤ ones pq.1 + ones pq.2 by omega)
    (gx.mul (gx.digits ij.1 pq.1) (gy.digits ij.2 pq.2))
  rwa [hn,AddSubgroup.mem_bot] at hu

end
end UnitDistance.Ihara.High.Fusion
