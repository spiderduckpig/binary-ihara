module

public import UnitDistance.Ihara.Three.RawOrderCoins
public import UnitDistance.Ihara.Three.Labels

@[expose] public section

/-!
# Binary weights at a split and near the slope boundary

A split whose low bits fail to vanish must account for every carry
across a prescribed gap. In a short interval just below a power of
two we can instead count the high bits exactly, retaining the weight
of the nonzero remainder for the leading case.
-/

namespace UnitDistance.Ihara.Three.Operators
open UnitDistance.BinaryTower (ones ones_block)
open UnitDistance.BinaryTower.Slope (carry ones_pos)
set_option autoImplicit false

/-- A summand outside the smaller lattice makes the total order large. -/
theorem split_ones {D L v w : ℕ} (hd : 2^(D+2*L+1) ∣ v) (hw : w ≤ v) (hn : ¬2^D ∣ w) :
    2*L ≤ ones (v-w) + ones w := by
  by_contra! h
  have hs : 2^(D+(2*L+1)) ∣ v-w+w := by
    rw [← Nat.add_assoc,Nat.sub_add_cancel hw]
    exact hd
  exact hn (carry hs (by omega)).2

/-- The bits from p through i−1 are all set. -/
theorem ones_below {i p d : ℕ} (hp : p ≤ i) (hd : 0 < d) (hlt : d ≤ 2^p) :
    ones (2^i - d) = i-p + ones (2^p - d) := by
  have he : 2^i = 2^p * (2^(i-p)-1) + 2^p := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by positivity : 0 < 2^(i-p)),
      ← pow_add,Nat.add_sub_of_le hp]
  have hx : 2^i - d = 2^p - d + 2^p * (2^(i-p)-1) := by omega
  rw [hx,ones_block p _ _ (by omega),ones_pred,Nat.add_comm]

/-- A deficit below a capped triple leaves two copies of the cap. -/
theorem coin_below {i p d : ℕ} (hp : p ≤ i) (hd : 0 < d) (hlt : d ≤ 2^p) :
    High.weight i (3*2^i - d) = i-p+2 + ones (2^p - d) := by
  have hi : 2^p ≤ 2^i := Nat.pow_le_pow_right (by decide) hp
  have he : 3*2^i - d = 2^i - d + 2^i * 2 := by omega
  rw [he,High.Profile.weight_two (show 2^i-d < 2^i by omega),ones_below hp hd hlt]
  omega

theorem coin_short {i p u : ℕ} (hp : p ≤ i)
    (h₁ : 3*2^i - 2^p < u) (h₂ : u < 3*2^i) : i-p+3 ≤ High.weight i u := by
  let d := 3*2^i - u
  have hd : 0 < d := by unfold d; omega
  have hlt : d < 2^p := by unfold d; omega
  have he : u = 3*2^i - d := by unfold d; omega
  rw [he,coin_below hp hd hlt.le]
  have := ones_pos (Nat.sub_pos_of_lt hlt)
  omega

theorem ones_short {i p d : ℕ} (hp : p ≤ i+1) (hd : 0 < d) (hlt : d < 2^p) :
    i+1-p+1 ≤ ones (2*2^i - d) := by
  rw [← pow_succ',ones_below hp hd hlt.le]
  have := ones_pos (Nat.sub_pos_of_lt hlt)
  omega

theorem coin_short_two {i p d : ℕ} (hp : p ≤ i+1) (hd : 0 < d) (hlt : d < 2^p) :
    i+1-p+1 ≤ High.weight i (2*2^i - d) := by
  have hi : 0 < 2^i := by positivity
  rw [High.weight_small i (2*2^i-d) (by omega)]
  exact ones_short hp hd hlt

variable {i k a m d : ℕ}

/-- At the midpoint the curvature weight is the length of the desired product. -/
theorem ones_mid (hk : a ≤ k) (hm : m ≤ a) :
    ones (2*2^k - 2^(a-m)) = k-a+1+m := by
  have hp : a-m ≤ k+1 := by omega
  rw [← pow_succ',ones_below hp (by positivity : 0 < 2^(a-m)) le_rfl,
    Nat.sub_self,show ones 0 = 0 by decide +kernel]
  omega

/-- Away from the midpoint one of the two deficits is strictly smaller
than the half interval and therefore contributes an extra letter. -/
theorem coin_piece_strict (hk : a ≤ k) (ha : 1 ≤ a) (hm : m ≤ 1)
    (hd : 0 < d) (hlt : d < 2^(a+1-m)) (hne : d ≠ 2^(a-m)) :
    k-a+4+2*m ≤ High.weight a (3*2^a - 2^(a+1-m) + d) + ones (2*2^k-d) := by
  have hM : 2^(a+1-m) = 2*2^(a-m) := by
    rw [show a+1-m = a-m+1 by omega,pow_succ']
  have hR : 2^(a-m) ≤ 2^a := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  rcases lt_or_gt_of_ne hne with h|h
  · have hr := ones_short (show a-m ≤ k+1 by omega) hd h
    by_cases h0 : m = 0
    · have hl : 1+1 ≤ High.weight a (3*2^a - 2^(a+1-m) + d) :=
        weight_ge_of_lt (by omega)
      omega
    · have hl := coin_short (u:=3*2^a - 2^(a+1-m) + d)
        (show a+1-m ≤ a by omega) (by omega) (by omega)
      omega
  · have hr := ones_short (show a+1-m ≤ k+1 by omega) hd hlt
    have hl := coin_short (u:=3*2^a - 2^(a+1-m) + d)
      (Nat.sub_le a m) (by omega) (by omega)
    omega

/-- The cross term uses a larger cap and two positive deficits. -/
theorem coin_cross (hi : a < i) (hm : m ≤ 1) (hd : 0 < d) (hlt : d < 2^(a+1-m)) :
    i-a+3+2*m ≤ High.weight i (3*2^i-d) + ones (2*2^a - 2^(a+1-m) + d) := by
  have hp : a+1-m ≤ i := by omega
  have hi' : 2^(a+1-m) ≤ 2^i := Nat.pow_le_pow_right (by decide) hp
  have ha : 2^(a+1-m) ≤ 2*2^a := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hl := coin_short (u:=3*2^i-d) hp (by omega) (by omega)
  have hr := ones_short (Nat.sub_le (a+1) m) (Nat.sub_pos_of_lt hlt) (by omega)
  rw [show 2*2^a - 2^(a+1-m) + d = 2*2^a - (2^(a+1-m)-d) by omega]
  omega

end UnitDistance.Ihara.Three.Operators
