module

public import UnitDistance.Ihara.Three.RawOrderCoins
public import UnitDistance.Ihara.Three.OperatorsCut

@[expose] public section

/-!
# The two open intervals for an extra equation

At target weight mK, with m odd, discarding the two upper tails forces
the part of cap K above K. The complementary part lies strictly between
(m−3)K and (m−1)K. Its first (m−3)K units use only coins of size at least
2K, leaving at least one smaller coin in every minimal decomposition.
-/

namespace UnitDistance.Ihara.Three
open UnitDistance.BinaryTower (ones)
open UnitDistance.BinaryTower.Slope (ones_pos)
open High (weight)
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {k j m u v : ℕ} {C : High.Cut}

theorem extra_weight_scale (k j m : ℕ) :
    weight (k+j) (m * 2^k) = weight j m := by
  have h := weight_split k j 0 m (by positivity)
  rw [zero_add, show ones 0 = 0 by decide +kernel, zero_add, Nat.mul_comm] at h
  exact h

theorem extra_weight_interval (hm : 1 < m) (ho : m%2 = 1)
    (hl : (m-3)*2^k < u) (hu : u < (m-1)*2^k) :
    weight j (m-3) + 1 ≤ weight (k+j) u := by
  cases j with
  | zero =>
    rw [Nat.add_zero]
    exact Nat.le_trans (Nat.add_le_add_right (weight_le _ _) _) (weight_ge_of_lt hl)
  | succ j =>
    let z := (m-3)/2
    have he : m-3 = z*2 := by unfold z; omega
    have he' : m-1 = z*2+2 := by omega
    have hl' : (m-3)*2^k = 2^(k+1)*z := by rw [he,pow_succ]; ring
    have hu' : (m-1)*2^k = 2^(k+1)*z + 2^(k+1) := by rw [he',pow_succ]; ring
    rw [hl'] at hl
    rw [hu'] at hu
    let a := u - 2^(k+1)*z
    have ha : a < 2^(k+1) := by unfold a; omega
    have hp := ones_pos (show 0 < a by unfold a; omega)
    have h := weight_split (k+1) j a z ha
    rw [show a + 2^(k+1)*z = u by unfold a; omega] at h
    have hz := extra_weight_scale 1 j z
    rw [pow_one,Nat.add_comm 1,← he] at hz
    rw [show k+j.succ = k+1+j by omega,h,hz]
    omega

theorem extra_split_bounds (hm : 1 < m) (ho : m%2 = 1)
    (h : u + v = m*2^k) (hu : u < (m-1)*2^k) (hv : v < 3*2^k) :
    weight j (m-3)+1 ≤ weight (k+j) u ∧ 2 ≤ weight k v := by
  have hl : (m-3)*2^k+3*2^k = m*2^k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have ht : (m-1)*2^k+2^k = m*2^k := by
    rw [← Nat.succ_mul, show (m-1).succ=m by omega]
  exact ⟨extra_weight_interval hm ho (by omega) hu,
    weight_ge_of_lt (show 1*2^k < v by omega)⟩

theorem extra_pole_ineq {s : ℕ} (hk : s < 2^k)
    (ht : C.a*2^j < C.b*(m-1)) (hu : (m-1)*2^k ≤ u) :
    C.a*2^(k+j) + s < C.b*u := by
  have h := Nat.mul_le_mul_right (2^k) (Nat.succ_le_of_lt ht)
  rw [Nat.succ_mul, Nat.mul_assoc, Nat.mul_assoc, ← pow_add, Nat.add_comm j] at h
  exact lt_of_lt_of_le (Nat.add_lt_add_left hk _) (h.trans (Nat.mul_le_mul_left _ hu))

end UnitDistance.Ihara.Three
