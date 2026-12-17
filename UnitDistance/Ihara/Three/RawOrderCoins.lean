module

public import UnitDistance.Ihara.Ranks.Top

@[expose] public section

/-!
# Capped binary weights across a split

With two caps K and I satisfying I = K · 2^j, splitting a weight just above
(s+1)I so that the part with cap I is below (s+1)I costs at least s+j+2
letters. Equality at the boundary instead costs at least s+j+1.
-/
namespace UnitDistance.Ihara.Three
open UnitDistance.BinaryTower Slope
open High (weight)
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem weight_le (j n : ℕ) : weight j n ≤ n := by
  have hp : 0 < 2^j := by positivity
  induction n with
  | zero =>
    rw [High.weight_small j 0 (by omega)]
    decide +kernel
  | succ n ih =>
    have he := High.weight_add j n 1
    rw [High.weight_small j 1 (by omega),show ones 1=1 by decide +kernel] at he
    omega

theorem weight_split (L j a b : ℕ) (ha : a < 2^L) :
    weight (L+j) (a + 2^L*b) = ones a + weight j b := by
  have hk : 0 < 2^L := by positivity
  have hp : 0 < 2^j := by positivity
  have hr : a + 2^L*(b%2^j) < 2^L*2^j := by
    have hs := Nat.mul_le_mul_left (2^L) (Nat.succ_le_of_lt (Nat.mod_lt b hp))
    rw [Nat.mul_succ] at hs
    omega
  have he : a + 2^L*b = a + 2^L*(b%2^j) + (2^L*2^j)*(b/2^j) := by
    rw [Nat.add_assoc,Nat.mul_assoc,← Nat.mul_add,Nat.mod_add_div]
  rw [he,weight,pow_add,Nat.add_mul_div_left _ _ (Nat.mul_pos hk hp),
    Nat.add_mul_mod_self_left,Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr,ones_block L _ _ ha,
    weight]
  omega

theorem weight_ge_of_lt {L y n : ℕ} (h : n*2^L < y) : n+1 ≤ weight L y := by
  have hp : 0 < 2^L := by positivity
  have ht := (Nat.le_div_iff_mul_le hp).mpr h.le
  unfold weight
  by_cases he : y/2^L=n
  · have hh := Nat.mod_add_div y (2^L)
    rw [he,Nat.mul_comm] at hh
    have := ones_pos (show 0 < y%2^L by omega)
    omega
  omega

private theorem weight_below_multiple (j s : ℕ) :
    s+j ≤ weight j ((s+1)*2^j-1) := by
  have hp : 0 < 2^j := by positivity
  have hl : j ≤ ones (2^j-1) := by
    have h := all_ones (n:=j) (y:=2^j-1) (z:=0)
      (by rw [add_zero,Nat.sub_add_cancel hp])
    rwa [show ones 0=0 by decide +kernel,add_zero] at h
  have he : (s+1)*2^j-1 = 2^j-1 + 2^j*s := by
    rw [Nat.add_mul,one_mul,Nat.mul_comm s]
    omega
  have hu : 2^j-1 < 2^j := by omega
  rw [he,weight,Nat.add_mul_div_left _ _ hp,Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]
  omega

theorem split_cost (L j s y z e : ℕ) (he : e ≤ 1)
    (hz : z < (s+1)*2^(L+j)) (ht : (s+1)*2^(L+j)+e ≤ y+z) :
    s+j+1+e ≤ weight L y + weight (L+j) z := by
  have hp : 0 < 2^L := by positivity
  let m := z / 2^L
  let r := z % 2^L
  let N := (s+1)*2^j
  have hN : (s+1)*2^(L+j) = 2^L*N := by unfold N; rw [pow_add]; ring
  rw [hN] at hz ht
  have hr : r < 2^L := Nat.mod_lt _ hp
  have hsum : r + 2^L*m = z := Nat.mod_add_div _ _
  have hm : m < N := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.mul_comm]; exact hz)
  let n := N-1-m
  have hn : m+n = N-1 := Nat.add_sub_of_le (Nat.le_sub_one_of_lt hm)
  have ha := weight_below_multiple j s
  change s+j ≤ weight j (N-1) at ha
  rw [← hn] at ha
  have hw := ha.trans ((High.weight_add j m n).trans (Nat.add_le_add_left (weight_le j n) _))
  have hb : 2^L*N = 2^L*m + n*2^L + 2^L := by
    have hx : N = m+n+1 := by omega
    rw [hx,Nat.mul_succ,Nat.mul_add,Nat.mul_comm n]
  have hd := weight_split L j r m hr
  rw [hsum] at hd
  have hy : n+1 ≤ weight L y := weight_ge_of_lt (by omega)
  by_cases h : r=0
  · by_cases h' : e=0
    · omega
    have hy' : n+1+1 ≤ weight L y := weight_ge_of_lt (by rw [Nat.succ_mul]; omega)
    omega
  · have := ones_pos (show 0 < r by omega)
    omega

theorem small_cost (L j d : ℕ) (hj : 0 < j) :
    j+4 ≤ weight L (3*2^(L+j)+d) := by
  have hp : 0 < 2^L := by positivity
  have h := Nat.lt_two_pow_self (n:=j)
  have hw : (3*2^j)*2^L ≤ 3*2^(L+j)+d := by
    rw [pow_add,Nat.mul_assoc,Nat.mul_comm (2^j)]
    omega
  have ht := (Nat.le_div_iff_mul_le hp).mpr hw
  unfold weight
  omega

end UnitDistance.Ihara.Three
