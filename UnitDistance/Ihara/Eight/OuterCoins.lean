module

public import UnitDistance.Ihara.Three.InverseSupport

@[expose] public section

/-!
# Isolating the lowest coin at a finite cap

At a weight divisible by D below a larger cap A, split off a positive
part paid for at cap D. If the split meets the cost at cap A then this
part must equal D. Otherwise either a carry is possible above D, or the
two nonempty residues below D already force an extra coin.
-/

namespace UnitDistance.Ihara.Eight
open UnitDistance.BinaryTower Slope
open High (weight)
open Three (weight_le weight_split)
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {a j n u v : ℕ}

theorem raise_cap (hj : j < a) (hu : 2*2^j ≤ u) : weight a u + 1 ≤ weight j u := by
  let d := a-j
  let q := u/2^j
  let r := u%2^j
  have hp : 0 < 2^j := by positivity
  have hd : 1 ≤ d := by unfold d; omega
  have hq : 2 ≤ q := (Nat.le_div_iff_mul_le hp).mpr hu
  have ht : weight d 2 = 1 := by
    have h : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    rw [High.weight_small d 2 (by omega)]
    decide +kernel
  have hh := High.weight_add d (q-2) 2
  rw [Nat.sub_add_cancel hq,ht] at hh
  have hq' := weight_le d (q-2)
  have hs := weight_split j d r q (Nat.mod_lt _ hp)
  rw [show j+d=a by unfold d; omega,show r+2^j*q=u from Nat.mod_add_div _ _] at hs
  change weight a u + 1 ≤ q + ones r
  omega

theorem split_cap (hj : j < a) (hu : 0 < u) (hne : u ≠ 2^j)
    (hd : 2^j ∣ u+v) : weight a (u+v) + 1 ≤ weight j u + weight a v := by
  by_cases hl : 2*2^j ≤ u
  · have := raise_cap hj hl
    have := High.weight_add a u v
    omega
  let d := a-j
  let r := u%2^j
  let s := v%2^j
  let p := u/2^j
  let q := v/2^j
  have ha : j+d=a := by unfold d; omega
  have hp : 0 < 2^j := by positivity
  have hr : r < 2^j := Nat.mod_lt _ hp
  have hs : s < 2^j := Nat.mod_lt _ hp
  have hu' : r + 2^j*p = u := Nat.mod_add_div _ _
  have hv' : s + 2^j*q = v := Nat.mod_add_div _ _
  have hr' : 0 < r := by
    by_cases h : u < 2^j
    · unfold r; rwa [Nat.mod_eq_of_lt h]
    unfold r
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  have hmod : (r+s)%2^j = 0 := by
    unfold r s
    rw [← Nat.add_mod,Nat.mod_eq_zero_of_dvd hd]
  have hsum : r+s = 2^j := by
    by_cases hlt : r+s < 2^j
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  have h₁ := ones_pos hr'
  have h₂ := ones_pos (show 0 < s by omega)
  have h₃ := weight_split j d s q hs
  rw [ha,hv'] at h₃
  have he : u+v=2^j*(p+1+q) := by
    rw [← hu',← hv',add_add_add_comm,hsum]
    ring
  have hh := High.weight_scale j d (p+1+q)
  rw [ha,← he] at hh
  have := High.weight_add d (p+1) q
  have := weight_le d (p+1)
  change weight a (u+v) + 1 ≤ p + ones r + weight a v
  omega

theorem drop_coin (hj : j < a) (hd : 2^j ∣ n) (hb : bit (2^j) n) :
    weight a (n-2^j) + 1 = weight a n := by
  obtain ⟨m,rfl⟩ := hd
  rw [bit_mul] at hb
  let d := a-j-1
  have ha : a = j+(1+d) := by unfold d; omega
  rw [ha,show 2^j*m-2^j = 2^j*(m-1) by rw [Nat.mul_sub,Nat.mul_one],
    High.weight_scale,High.weight_scale]
  have h₁ := weight_split 1 d 0 (m/2) (by decide)
  have h₂ := weight_split 1 d 1 (m/2) (by decide)
  rw [pow_one,show 0+2*(m/2) = m-1 by omega,show ones 0=0 by decide +kernel] at h₁
  rw [pow_one,show 1+2*(m/2) = m by omega,show ones 1=1 by decide +kernel] at h₂
  omega

theorem above_double (hj : j < a) (hn : 2*2^a ≤ n) (hd : 2^j ∣ n)
    (hb : bit (2^j) n) : 2*2^a ≤ n-2^j := by
  have h₁ : 2^j ∣ 2*2^a := dvd_mul_of_dvd_right (pow_dvd_pow 2 hj.le) _
  have h₂ : 2*2^a < n := by
    apply hn.lt_of_ne
    intro he
    obtain ⟨m,hm⟩ := pow_dvd_pow 2 hj.le
    rw [← he,hm,Nat.mul_left_comm,bit_mul] at hb
    omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₂) (Nat.dvd_sub hd h₁)
  omega

theorem bit_above (hn : 2*2^a ≤ n) (hn' : n < 3*2^a) : ¬ bit (2^a) n := by
  have hp : 0 < 2^a := by positivity
  have hm : n/2^a = 2 := by
    have hh := (Nat.le_div_iff_mul_le hp).mpr hn
    have hl := (Nat.div_lt_iff_lt_mul hp).mpr hn'
    omega
  have ht : n.testBit a = false := by
    simp [Nat.testBit,Nat.shiftRight_eq_div_pow,hm]
  simp [bit,Nat.and_two_pow,ht,hp.ne]

end UnitDistance.Ihara.Eight
