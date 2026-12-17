module

public import UnitDistance.BinaryTower.FusionDigits

@[expose] public section

/-! One-sided normalization by matching the coefficients at powers of two.
In each new filtration degree only one additional bounded carry is needed. -/
namespace UnitDistance.BinaryTower.Slope.Fusion
open PowerSeries Finset Trace.Raw Weights
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
variable {R : Type*} [Ring R] [CharP R 2]
    {W : ℕ → AddSubgroup R} {x y : ℕ → R} {C : Cut} {L : ℕ}

def other (P : (PowerSeries R)ˣ) (a b : ℕ) :=
  ∑ i ∈ range b, value P a i * coeff (b-i) P.val

theorem value_rule (P : (PowerSeries R)ˣ) (hp : coeff 0 P.val = 1) (a b : ℕ) :
    value P a b = (if bit a b then coeff b P.val else 0) + other P a b := by
  have he := congrArg (coeff b) (flow_right P a)
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,
    Nat.sub_self,hp,mul_one,D_bit] at he
  rw [← he]
  change value P a b = other P a b + value P a b + other P a b
  rw [add_comm _ (value P a b),add_assoc,twice,add_zero]

theorem gap {b : ℕ} (hb : 0 < b) (he : b ≠ low b) :
    C.a * low b < C.b * b := by
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hb.ne'
  rw [low_mul k (Nat.odd_iff.mp hm)] at he ⊢
  have hm' : 3 ≤ m := by
    rw [Nat.odd_iff] at hm
    have : m ≠ 1 := by rintro rfl; exact he (mul_one _)
    omega
  rw [mul_comm C.a,mul_left_comm C.b]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  have h := Nat.mul_le_mul_left C.b hm'
  have := C.hi
  omega

def agrees (W : ℕ → AddSubgroup R) (x y : ℕ → R) (n b : ℕ) : Prop :=
  pc (source x y) b - entry x y b ∈ W n ∧
  ∀ a, 0 < a → qc (source x y) a b - value (product x y) a b ∈ W n

variable (h : separate x y) (gx : Weights W x) (gy : Weights W y) (hn : W (L+1) = ⊥)
include h gx gy hn

theorem remainder_agrees {n b K : ℕ} (hd : 2^(K+L) ∣ b)
    (ih : ∀ c, 2^K ∣ c → agrees W x y n c) {a : ℕ} (ha : 0 < a) :
    resto (source x y) a b - other (product x y) a b ∈ W (n+1) := by
  let gz := preserves gx gy
  rw [resto,other,← sum_sub_distrib]
  apply AddSubgroup.sum_mem
  intro i hi
  have hi' := mem_range.mp hi
  have hj := Nat.sub_pos_of_lt hi'
  have he : i+(b-i)=b := Nat.add_sub_of_le hi'.le
  have hm := gx.mul ((gz.both i).2 a) (gz.both (b-i)).1
  have hp := gx.mul (digits gx gy h a i) (entry_digits gx gy (b-i))
  by_cases hi₀ : i = 0
  · have hz : value (product x y) a 0 = 0 := by
      rw [value_rule _ (entry_zero x y) a 0,ite_eq_right (fun hh => ha.not_ge (bit_le hh))]
      simp [other]
    rw [hi₀,qc_zero,hz,zero_mul,zero_mul,sub_zero]
    exact AddSubgroup.zero_mem _
  by_cases ht : ones i + ones (b-i) ≤ L
  · have hd' : 2^(K+L) ∣ i+(b-i) := by rwa [he]
    obtain ⟨h₁,h₂⟩ := carry hd' ht
    have hx := gx.mul ((ih i h₁).2 a ha) (gx.anti (ones_pos hj) (gz.both (b-i)).1)
    have hy := gx.mul (gx.anti (ones_pos (Nat.pos_of_ne_zero hi₀)) (digits gx gy h a i))
      (ih (b-i) h₂).1
    rw [add_comm 1] at hy
    have hu := (W (n+1)).add_mem hx hy
    rw [sub_mul,mul_sub,sub_add_sub_cancel] at hu
    exact hu
  have hu := gx.anti (by omega : L+1 ≤ ones i + ones (b-i))
    ((W _).sub_mem hm hp)
  rw [hn,AddSubgroup.mem_bot] at hu
  exact hu.symm ▸ (AddSubgroup.zero_mem (W (n+1)))

theorem normalized_high (hx : Anchors C x L) (hy : Anchors C y L) (n : ℕ) :
    ∀ b, 2^(far L+n*L) ∣ b → agrees W x y n b := by
  induction n with
  | zero =>
    intro b _
    exact ⟨gx.anti (Nat.zero_le _) ((W _).sub_mem ((preserves gx gy).both b).1
      (entry_digits gx gy b)),fun a ha => gx.anti (Nat.zero_le _)
      ((W _).sub_mem (((preserves gx gy).both b).2 a) (digits gx gy h a b))⟩
  | succ n ih =>
    intro b hd
    rw [Nat.succ_mul,← add_assoc] at hd
    have hr := fun (a : ℕ) (ha : 0 < a) => remainder_agrees h gx gy hn hd ih ha
    by_cases hb : b = 0
    · subst b
      refine ⟨by rw [pc_zero,entry_zero,sub_self]; exact AddSubgroup.zero_mem _,?_⟩
      intro a ha
      rw [qc_zero,value_rule _ (entry_zero x y),ite_eq_right (fun hh => ha.not_ge (bit_le hh))]
      simp [other]
    have hp : pc (source x y) b - entry x y b ∈ W (n+1) := by
      by_cases he : b = low b
      · obtain ⟨i,hi⟩ := (low_bit (Nat.pos_of_ne_zero hb)).2
        rw [he.trans hi,pc_power,source,sub_self]
        exact AddSubgroup.zero_mem _
      have hd' := dvd_trans (pow_dvd_pow 2 (by omega : far L ≤ far L+n*L+L)) hd
      have ho := high_product h hx hy gx gy hn hd' (gap (Nat.pos_of_ne_zero hb) he)
      rw [value_rule _ (entry_zero x y),ite_eq_left (low_bit (Nat.pos_of_ne_zero hb)).1] at ho
      have hv : entry x y b = other (product x y) (low b) b :=
        add_right_cancel (ho.trans (twice _).symm)
      rw [pc_pos _ (Nat.pos_of_ne_zero hb),ite_eq_right he,hv]
      exact hr _ (low_pos hb)
    refine ⟨hp,?_⟩
    intro a ha
    rw [qc_pos _ a (Nat.pos_of_ne_zero hb),value_rule _ (entry_zero x y),
      add_sub_add_comm]
    apply AddSubgroup.add_mem
    · split
      · exact hp
      · rw [sub_self]; exact AddSubgroup.zero_mem _
    exact hr a ha

end
end UnitDistance.BinaryTower.Slope.Fusion
