module

public import UnitDistance.Ihara.Three.RawOrderCoins

@[expose] public section

/-! Taylor substitution retaining the Lucas bit test, and a highest-bit version
of capped support for Taylor indices that need not be powers of two. -/
namespace UnitDistance.Ihara.Three
open UnitDistance.BinaryTower Slope Finset PowerSeries
open High (weight)
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

theorem split_low {n d : ℕ} (hd : 0 < d) (hi : d < 2^n) :
    ∃ J, 0 < J ∧ J ≤ d ∧ bit J (3*2^n+d) ∧ (2^n-d-J) &&& J = 0 := by
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  have hk : 0 < 2^k := by positivity
  have hc := Nat.odd_iff.mp hm
  have hj : 2^k ≤ 2^k*m := Nat.le_mul_of_pos_right _ (by omega)
  have hkn : k+1 ≤ n := by
    by_contra! hn
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ k)
    omega
  obtain ⟨t,ht⟩ := pow_dvd_pow 2 hkn
  rw [pow_succ,Nat.mul_assoc] at ht
  rw [ht] at hi
  have hm' := (Nat.mul_lt_mul_left hk).mp hi
  refine ⟨2^k,hk,hj,?_,?_⟩
  · rw [ht,show 3*(2^k*(2*t))+2^k*m = 2^k*(3*(2*t)+m) by ring,bit_mul]
    omega
  · have he : 2^k*(2*t)-2^k*m-2^k = 2^k*(2*t-m-1) := by
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one]
    rw [ht,he,clear_mul]
    omega

variable {R : Type*} [Ring R] [CharP R 2] {W : ℕ → AddSubgroup R} {x : ℕ → R}

theorem substitute_bits (P : (PowerSeries R)ˣ) {a c b : ℕ}
    (T : AddSubgroup R)
    (hm : ∀ i < c, ∀ y z, y+z=b → bit i y → value P a y * value P (c-i) z ∈ T)
    (hc : c &&& a = 0) :
    value P (a+c) b - (if bit c b then value P a b else 0) ∈ T := by
  have he := congrArg (coeff b) (differentiate P (D_disjoint hc P.val))
  rw [map_sub,map_sum,D_bit] at he
  unfold value
  rw [he]
  refine T.sum_mem (fun i hi => ?_)
  rw [coeff_mul]
  apply T.sum_mem
  intro p hp
  rw [D_bit]
  split
  · exact hm i (mem_range.mp hi) p.1 p.2 (mem_antidiagonal.mp hp) (by assumption)
  · rw [zero_mul]
    exact T.zero_mem

theorem weight_support_lt (g : Weights W x) (j b : ℕ) {a : ℕ}
    (ha : 0 < a) (ht : a < 2^(j+1)) :
    value (series x) a b ∈ W (weight j b) := by
  by_cases h : a ≤ 2^j
  · exact High.weight_support g j b a ha h
  have hp : 0 < 2^j := by positivity
  rw [pow_succ] at ht
  let c := a-2^j
  have hc : c < 2^j := by unfold c; omega
  have hjoin : value (series x) (2^j+c) b -
      (if bit c b then value (series x) (2^j) b else 0) ∈ W (weight j b) := by
    refine substitute (series x) hp (W (weight j b)) ?_ (clear_smaller hc)
    intro i hi y z hyz
    subst b
    exact g.anti (High.weight_add j y z)
      (g.mul (High.weight_support g j y _ hp le_rfl)
        (High.weight_support g j z _ (by omega) (by omega)))
  have hs : (if bit c b then value (series x) (2^j) b else 0) ∈ W (weight j b) := by
    split
    · exact High.weight_support g j b _ hp le_rfl
    · exact (W _).zero_mem
  have hu := (W _).add_mem hjoin hs
  rwa [sub_add_cancel,show 2^j+c=a by unfold c; omega] at hu

theorem boundary (x : ℕ → R) (n : ℕ) :
    value (series x) (2^n) (3*2^n) = 0 := by
  have hp : 0 < 2^n := by positivity
  have hh := low_mul n (m:=3) (by decide)
  have hv := normalized x (b:=2^n*3) (by positivity) (by omega)
  rw [hh] at hv
  rwa [Nat.mul_comm 3]

end
end UnitDistance.Ihara.Three
