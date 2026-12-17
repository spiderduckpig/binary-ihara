module

public import UnitDistance.Ihara.Three.OperatorsAct

@[expose] public section

/-!
# Conjugation of the bit diagonals

The reversed operators inherit the identities of bit masks. Applying
these identities to the constant unit gives the corresponding relations
among the reversed Taylor coefficients.
-/
namespace UnitDistance.Ihara.Three.Operators
open UnitDistance.BinaryTower.Slope
open MulOpposite Finset PowerSeries
set_option autoImplicit false
noncomputable section

variable {B V : Type} [Ring B] [AddCommGroup V] [Module B V] (x : ℕ → B)

theorem T_as_sum (a : ℕ) (z : ℕ → V) :
    T x a z = ∑ h ∈ range (a+1), act (flow (P x) (a-h)) (mask h z) := by
  funext n
  simp only [T_apply,entry,q,value,sum_smul,Finset.sum_apply,act_apply,mask_apply]
  rw [sum_comm (s:=range (a+1))]
  refine sum_congr rfl (fun v _ => ?_)
  refine sum_congr rfl (fun h _ => ?_)
  split <;> simp

theorem act_injective (A : (PowerSeries Bᵐᵒᵖ)ˣ) :
    Function.Injective (act (V:=V) A.val) := by
  have h : Function.LeftInverse (act (V:=V) A.inv) (act A.val) := by
    intro z
    rw [← act_mul,A.val_inv,act_one]
  exact h.injective

variable [CharP B 2]

theorem T_conjugate (a : ℕ) (z : ℕ → V) :
    T x a z = act (P x).inv (mask a (act (P x).val z)) := by
  rw [T_as_sum,mask_act,map_sum]
  refine sum_congr rfl (fun h _ => ?_)
  rw [← act_mul,flow]

theorem act_T (a : ℕ) (z : ℕ → V) :
    act (P x).val (T x a z) = mask a (act (P x).val z) := by
  rw [T_conjugate,← act_mul,(P x).inv_val,act_one]

theorem T_idem (a : ℕ) (z : ℕ → V) : T x a (T x a z) = T x a z := by
  apply act_injective (P x)
  rw [act_T,act_T]
  funext n
  simp only [mask_apply]
  split <;> rfl

theorem T_comm (a c : ℕ) (z : ℕ → V) : T x a (T x c z) = T x c (T x a z) := by
  apply act_injective (P x)
  simp only [act_T]
  funext n
  simp only [mask_apply]
  split_ifs <;> rfl

theorem T_disjoint {a c : ℕ} (h : a &&& c = 0) (z : ℕ → V) :
    T x a (T x c z) = T x (a+c) z := by
  apply act_injective (P x)
  simp only [act_T]
  funext n
  simp only [mask_apply]
  have he := bit_add h n
  split_ifs <;> tauto

theorem q_eq_T_one (a : ℕ) :
    q x a = T x a (fun v => if v = 0 then (1:B) else 0) :=
  funext fun n => (T_one x a n).symm

theorem T_q_idem (a : ℕ) : T x a (q x a) = q x a := by
  rw [q_eq_T_one,T_idem]

theorem T_q_comm (a c : ℕ) : T x a (q x c) = T x c (q x a) := by
  rw [q_eq_T_one,q_eq_T_one,T_comm]

theorem T_q_disjoint {a c : ℕ} (h : a &&& c = 0) : T x a (q x c) = q x (a+c) := by
  rw [q_eq_T_one,q_eq_T_one,T_disjoint x h]

end
end UnitDistance.Ihara.Three.Operators
