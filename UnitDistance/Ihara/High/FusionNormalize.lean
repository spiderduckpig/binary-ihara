module

public import UnitDistance.Ihara.High.FusionProduct
public import UnitDistance.BinaryTower.FusionNormalize

@[expose] public section

/-!
# Normalizing a product at breaks below three

When a positive weight has more than one bit, its quotient by the
lowest bit is an odd number at least three. Hence the lowest-bit
coefficient of the product still vanishes at every required scale.
-/
namespace UnitDistance.Ihara.High.Fusion
open UnitDistance.BinaryTower.Trace.Raw (low low_pos)
open UnitDistance.BinaryTower.Slope (Weights low_mul low_bit pc pc_power pc_zero pc_pos qc_zero
  qc_pos bit_le twice)

export UnitDistance.BinaryTower.Slope.Fusion (other value_rule agrees remainder_agrees)

set_option autoImplicit false
noncomputable section

variable {R : Type*} [Ring R] [CharP R 2]
    {W : ℕ → AddSubgroup R} {x y : ℕ → R} {C : Cut} {L : ℕ}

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

variable (h : separate x y) (gx : Weights W x) (gy : Weights W y) (hn : W (L+1) = ⊥)
include h gx gy hn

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
end UnitDistance.Ihara.High.Fusion
