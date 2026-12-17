module

public import UnitDistance.Ihara.Three.InverseSupport

@[expose] public section

/-!
# Low-bit recursion for the inverse series

Acting by the inverse on the unit sequence gives the reversed inverse
coefficients. Every positive Taylor operator annihilates this sequence.
At a set bit of the target weight its equation is triangular with
diagonal coefficient one.
-/

namespace UnitDistance.Ihara.Three.Operators
open UnitDistance.BinaryTower Slope
open MulOpposite Finset PowerSeries
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
    {F : Flag K B} {x : ℕ → B}

namespace Leading

def invSeq (x : ℕ → B) (n : ℕ) := unop (coeff n (P x).inv)

theorem invSeq_zero (x : ℕ → B) : invSeq x 0 = 1 := by
  have h := congrArg (coeff 0) (P x).inv_val
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_self,P,pc_coeff,pc_zero,
    mul_one,coeff_one,ite_true] at h
  rw [invSeq,P,h,unop_one]

variable [CharP B 2]

theorem T_invSeq (x : ℕ → B) {a : ℕ} (ha : 0 < a) : T x a (invSeq x) = 0 := by
  let δ := fun n : ℕ => if n=0 then (1:B) else 0
  have hδ : invSeq x = act (P x).inv δ := by
    funext n
    rw [act_apply,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
    · simp [δ,invSeq]
    intro v _ hv
    simp [δ,hv]
  have hm : mask a δ = 0 := by
    funext n
    by_cases hn : n=0
    · simp [hn,mask_apply,bit,ha.ne]
    simp [mask_apply,δ,hn]
  rw [hδ,T_conjugate,← act_mul,(P x).inv_val,act_one,hm,map_zero]

theorem inv_rec (x : ℕ → B) {a n : ℕ} (ha : 0 < a) (h : bit a n) :
    invSeq x n = ∑ v ∈ range n, entry x a v (n-v) * invSeq x v := by
  have he := congrFun (T_invSeq x ha) n
  rw [T_split,ite_eq_left h,Pi.zero_apply] at he
  exact add_left_cancel (he.trans (twice _).symm)

end Leading
open Leading
variable [CharP B 2]

theorem inv_digits (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1) (n : ℕ) :
    unop (coeff n (P x).inv) ∈ F (ones n) := by
  change invSeq x n ∈ F (ones n)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n=0
    · rw [h,show ones 0=0 by decide +kernel,hf.whole]; trivial
    rw [inv_rec x (Trace.Raw.low_pos h) (low_bit (Nat.pos_of_ne_zero h)).1]
    apply Submodule.sum_mem
    intro v hv
    rw [mem_range] at hv
    have hh := ones_add (n-v) v
    rw [Nat.sub_add_cancel hv.le] at hh
    exact hf.anti hh (hf.mul (entry_ones hf hx _ _ _) (ih v hv))

end
end UnitDistance.Ihara.Three.Operators
