module

public import UnitDistance.Ihara.Three.OperatorsData

@[expose] public section

/-!
# Left action of a reversed series

A series over the opposite ring acts by left convolution after reversing
its coefficients. This action reverses products. The bit diagonal satisfies
a Taylor product rule with respect to the action.
-/
namespace UnitDistance.Ihara.Three.Operators
open UnitDistance.BinaryTower.Slope
open MulOpposite Finset PowerSeries
set_option autoImplicit false
noncomputable section

variable {B V : Type} [Ring B] [AddCommGroup V] [Module B V]

def act (A : PowerSeries Bᵐᵒᵖ) : (ℕ → V) →+ (ℕ → V) where
  toFun z n := ∑ v ∈ range (n+1), unop (coeff (n-v) A) • z v
  map_zero' := by ext; simp
  map_add' z t := by ext; simp only [Pi.add_apply,smul_add,sum_add_distrib]

def mask (a : ℕ) : (ℕ → V) →+ (ℕ → V) where
  toFun z n := if bit a n then z n else 0
  map_zero' := by ext; simp
  map_add' z t := by ext; simp only [Pi.add_apply]; split <;> simp

theorem act_apply (A : PowerSeries Bᵐᵒᵖ) (z : ℕ → V) (n : ℕ) :
    act A z n = ∑ v ∈ range (n+1), unop (coeff (n-v) A) • z v := rfl

theorem mask_apply (a : ℕ) (z : ℕ → V) (n : ℕ) :
    mask a z n = if bit a n then z n else 0 := rfl

theorem act_one (z : ℕ → V) : act (1 : PowerSeries Bᵐᵒᵖ) z = z := by
  funext n
  rw [act_apply,sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self _))]
  · simp
  intro v hv hvn
  rw [mem_range] at hv
  rw [coeff_one,ite_eq_right (show n-v ≠ 0 by omega),unop_zero,zero_smul]

theorem triangle (n : ℕ) (f : ℕ → ℕ → V) :
    (∑ v ∈ range (n+1), ∑ w ∈ range (v+1), f v w) =
    ∑ w ∈ range (n+1), ∑ t ∈ range (n-w+1), f (w+t) w := by
  calc
    _ = ∑ v ∈ range (n+1), ∑ w ∈ range (n+1), if w ≤ v then f v w else 0 := by
      refine sum_congr rfl (fun v hv => ?_)
      rw [mem_range] at hv
      rw [← sum_filter, show (range (n+1)).filter (· ≤ v) = range (v+1) by
        ext; simp only [mem_filter,mem_range]; omega]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun w hw => ?_)
      rw [mem_range] at hw
      rw [← sum_filter]
      symm
      apply sum_bij' (fun t _ => w+t) (fun v _ => v-w)
      · simp only [mem_filter,mem_range]; intros; omega
      · simp only [mem_filter,mem_range]; intros; omega
      · intros; omega
      · simp only [mem_filter,mem_range]; intros; omega
      · intros; rfl

theorem act_mul (A H : PowerSeries Bᵐᵒᵖ) (z : ℕ → V) :
    act (A * H) z = act H (act A z) := by
  funext n
  simp only [act_apply,smul_sum]
  rw [triangle]
  refine sum_congr rfl (fun w hw => ?_)
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,unop_sum,sum_smul]
  refine sum_congr rfl (fun t ht => ?_)
  rw [unop_mul,Nat.add_sub_cancel_left, Nat.sub_add_eq, mul_smul]

variable [CharP B 2]

theorem bit_vandermonde (a v u : ℕ) (b : B) :
    (if bit a (v+u) then b else 0) =
      ∑ h ∈ range (a+1), if bit h v then if bit (a-h) u then b else 0 else 0 := by
  have he := congrArg (fun m : ℕ => (m : B) * b) (Nat.add_choose_eq v u a)
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.cast_sum,
    Nat.cast_mul,choose_eq,sum_mul] at he
  rw [ite_mul,one_mul,zero_mul] at he
  refine he.trans (sum_congr rfl (fun h _ => ?_))
  split_ifs <;> simp

theorem mask_act (a : ℕ) (A : PowerSeries Bᵐᵒᵖ) (z : ℕ → V) :
    mask a (act A z) = ∑ h ∈ range (a+1), act (D (a-h) A) (mask h z) := by
  funext n
  simp only [mask_apply,act_apply,Finset.sum_apply,D_bit]
  rw [sum_comm (s:=range (a+1))]
  trans ∑ v ∈ range (n+1), (if bit a n then unop (coeff (n-v) A) else 0) • z v
  · by_cases h : bit a n <;> simp [h]
  refine sum_congr rfl (fun v hv => ?_)
  rw [mem_range] at hv
  have he := bit_vandermonde a v (n-v) (unop (coeff (n-v) A))
  rw [show v+(n-v) = n by omega] at he
  rw [he,sum_smul]
  refine sum_congr rfl (fun h _ => ?_)
  split_ifs <;> simp

end
end UnitDistance.Ihara.Three.Operators
