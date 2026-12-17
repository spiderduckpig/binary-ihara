module

public import UnitDistance.BinaryTower.Anchors

@[expose] public section

/-! Substitution of s² for s, allowing noncommuting coefficients. -/
namespace UnitDistance.BinaryTower.Slope
open PowerSeries Finset
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
variable {R : Type*} [Ring R]

def inflate (P : PowerSeries R) := PowerSeries.mk fun b =>
  if b%2=0 then coeff (b/2) P else 0

theorem inflate_even (P : PowerSeries R) (i : ℕ) :
    coeff (2*i) (inflate P) = coeff i P := by
  simp [inflate]

theorem inflate_odd (P : PowerSeries R) {i : ℕ} (hi : i%2=1) :
    coeff i (inflate P) = 0 := by
  simp [inflate,hi]

theorem inflate_one : inflate (1 : PowerSeries R) = 1 := by
  ext b
  rw [inflate,coeff_mk,coeff_one,coeff_one]
  split_ifs <;> first | rfl | omega

theorem inflate_mul (P S : PowerSeries R) : inflate (P*S) = inflate P * inflate S := by
  ext b
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rcases Nat.mod_two_eq_zero_or_one b with he|he
  · obtain ⟨n,rfl⟩ : ∃ n, b=2*n := ⟨b/2,by omega⟩
    rw [inflate_even,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ,sum_range_succ,Nat.sub_self,Nat.sub_self,inflate_even,
      show coeff 0 (inflate S) = coeff 0 S from inflate_even S 0,pair_range]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inflate_even,← Nat.mul_sub_left_distrib,inflate_even,
      inflate_odd P (by omega : (2*i+1)%2=1),zero_mul,add_zero]
  · rw [inflate_odd _ he]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rcases Nat.mod_two_eq_zero_or_one i with hm|hm
    · rw [inflate_odd S (by omega : (b-i)%2=1),mul_zero]
    rw [inflate_odd P hm,zero_mul]

def inflateUnit (P : (PowerSeries R)ˣ) : (PowerSeries R)ˣ :=
  ⟨inflate P.val,inflate P.inv,by rw [← inflate_mul,P.val_inv,inflate_one],
    by rw [← inflate_mul,P.inv_val,inflate_one]⟩

variable [CharP R 2]

theorem bit_even {a b : ℕ} (h : bit a (2*b)) : a%2=0 := by
  have hh : 1 &&& (2*b &&& a) = 1 &&& a := congrArg (fun k => 1 &&& k) h
  rw [← Nat.and_assoc,Nat.one_and_eq_mod_two,Nat.one_and_eq_mod_two] at hh
  simpa using hh.symm

theorem D_inflate_even (P : PowerSeries R) (a : ℕ) :
    D (2*a) (inflate P) = inflate (D a P) := by
  ext b
  rw [D_bit]
  rcases Nat.mod_two_eq_zero_or_one b with he|he
  · obtain ⟨n,rfl⟩ : ∃ n, b=2*n := ⟨b/2,by omega⟩
    simp only [inflate_even,D_bit,bit_double]
  rw [inflate_odd _ he,inflate_odd _ he,ite_self]

theorem D_inflate_odd (P : PowerSeries R) {a : ℕ} (ha : a%2=1) :
    D a (inflate P) = 0 := by
  ext b
  rw [D_bit,map_zero]
  rcases Nat.mod_two_eq_zero_or_one b with he|he
  · obtain ⟨n,rfl⟩ : ∃ n, b=2*n := ⟨b/2,by omega⟩
    exact ite_eq_right fun h => by have := bit_even h; omega
  rw [inflate_odd _ he,ite_self]

theorem flow_even (P : (PowerSeries R)ˣ) (a : ℕ) :
    flow (inflateUnit P) (2*a) = inflate (flow P a) := by
  simp only [flow,inflateUnit,D_inflate_even,inflate_mul]

theorem flow_odd (P : (PowerSeries R)ˣ) {a : ℕ} (ha : a%2=1) :
    flow (inflateUnit P) a = 0 := by
  simp only [flow,inflateUnit,D_inflate_odd _ ha,zero_mul]

end
end UnitDistance.BinaryTower.Slope
