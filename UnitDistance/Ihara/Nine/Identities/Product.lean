module

public import UnitDistance.Ihara.Nine.Identities.Inverse

@[expose] public section

/-! The paired recurrence follows from the Taylor product with the
inverse power series and the normalization at the lowest set bit. -/
namespace UnitDistance.Ihara.Nine.Identities.Fast
open UnitDistance.BinaryTower Slope PowerSeries Finset
open Trace.Raw (low low_pos)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
noncomputable section

variable {A : Type} [Ring A] {x : ℕ → A} {W : ℕ → AddSubgroup A} {a b : ℕ}

def inv (x : ℕ → A) (b : ℕ) := coeff b (series x).inv

theorem inv_zero (x : ℕ → A) : inv x 0 = 1 := by
  have h := congrArg (coeff 0) (series x).val_inv
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa [pc_coeff,pc_zero,inv] using h

theorem inv_depth (g : Weights W x) (b : ℕ) : inv x b ∈ W (ones b) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hb : b = 0
    · rw [hb,inv_zero,show ones 0 = 0 by decide +kernel]
      exact g.unit
    have h := congrArg (coeff b) (series x).inv_val
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,
      Nat.sub_self,pc_coeff,pc_zero,mul_one,coeff_one,ite_eq_right hb] at h
    have hm : (∑ i ∈ range b, coeff i (series x).inv * coeff (b-i) (series x).val)
        ∈ W (ones b) := by
      apply AddSubgroup.sum_mem
      intro i hi
      have hl := mem_range.mp hi
      have ht := ones_add i (b-i)
      rw [Nat.add_sub_of_le hl.le] at ht
      rw [pc_coeff]
      exact g.anti ht (g.mul (ih i hl) (g.both _).1)
    rw [add_eq_zero_iff_eq_neg.mp h] at hm
    exact (W _).neg_mem_iff.mp hm

def middle (x : ℕ → A) (b : ℕ) (p : ℕ → Prop) [DecidablePred p] :=
  ∑ i ∈ range b, if 0 < i ∧ p i then pc x i * inv x (b-i) else 0

def initial (x : ℕ → A) (b : ℕ) := if b = low b then pc x b else 0

def leading (x : ℕ → A) (a b : ℕ) :=
  if a ≤ 1 then initial x b else if bit a b then pc x b else 0

def target (x : ℕ → A) (a b : ℕ) :=
  if a = 0 then pc x b else if a = 1 then inv x b else value (series x) a b

theorem split_product (x : ℕ → A) (hb : 0 < b) :
    inv x b + (pc x b + middle x b (bit (low b)) +
      middle x b (fun i => ¬ bit (low b) i)) = 0 := by
  have h := congrArg (coeff b) (series x).val_inv
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,
    Nat.sub_self,pc_coeff,show coeff 0 (series x).inv = 1 from inv_zero x,
    mul_one,coeff_one,ite_eq_right hb.ne'] at h
  have he : (∑ i ∈ range b, coeff i (series x).val * coeff (b-i) (series x).inv) =
      inv x b + (middle x b (bit (low b)) + middle x b (fun i => ¬ bit (low b) i)) := by
    have hz : inv x b = ∑ i ∈ range b, if i = 0 then inv x b else 0 := by
      simp [mem_range,hb]
    unfold middle
    conv_rhs => lhs; rw [hz]
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    rw [pc_coeff]
    by_cases hi : i = 0
    · simp [hi,pc_zero,inv]
    by_cases hc : bit (low b) i <;> simp [hi,hc,Nat.pos_of_ne_zero hi,inv]
  rw [he] at h
  rw [← h]
  abel

variable [CharP A 2]

theorem extracted (x : ℕ → A) (ha : 0 < a) (b : ℕ) :
    value (series x) a b =
      (if bit a b then pc x b else 0) + middle x b (bit a) := by
  rw [value,flow,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ,Nat.sub_self,D_bit,pc_coeff,
    show coeff 0 (series x).inv = 1 from inv_zero x,mul_one,add_comm]
  apply congrArg (fun t => (if bit a b then pc x b else 0) + t)
  unfold middle
  refine sum_congr rfl (fun i _ => ?_)
  rw [D_bit,pc_coeff]
  by_cases hi : i = 0
  · simp [hi,bit,ha.ne,ha.ne']
  by_cases hc : bit a i <;> simp [hc,Nat.pos_of_ne_zero hi,inv]

theorem series_step (x : ℕ → A) (hb : 0 < b) :
    pc x b = initial x b + middle x b (bit (low b)) := by
  have h : value (series x) (low b) b = initial x b := by
    by_cases he : b = low b
    · rw [initial,ite_eq_left he,← he,qc_value x hb,qc_diag x hb]
    rw [initial,ite_eq_right he,normalized x hb he]
  rw [← h,extracted x (low_pos hb.ne'),ite_eq_left (low_bit hb).1,
    add_assoc,twice,add_zero]

theorem inverse_step (x : ℕ → A) (hb : 0 < b) :
    inv x b = initial x b + middle x b (fun i => ¬ bit (low b) i) := by
  have h := split_product x hb
  rw [series_step x hb,add_assoc (initial x b),twice,add_zero] at h
  exact add_right_cancel (h.trans (twice _).symm)

theorem target_eq (x : ℕ → A) (a : ℕ) (hb : 0 < b) :
    target x a b = leading x a b + middle x b (useLeft a b) := by
  by_cases ha : a = 0
  · subst a
    simpa [target,leading,middle,useLeft] using series_step x hb
  by_cases h : a = 1
  · subst a
    simpa [target,leading,middle,useLeft] using inverse_step x hb
  simpa [target,leading,middle,useLeft,ha,h,show ¬ a ≤ 1 by omega] using
    extracted x (Nat.pos_of_ne_zero ha) b

end
end UnitDistance.Ihara.Nine.Identities.Fast
