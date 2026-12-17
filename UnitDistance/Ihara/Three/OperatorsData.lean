module

public import UnitDistance.BinaryTower.Canonical
public import Mathlib.Algebra.Algebra.Opposite

@[expose] public section

/-!
# Triangular Taylor operators on the integer lattice

The first index is a Taylor order, including arbitrary sums of disjoint
bits. For a matrix entry the next indices are the input weight and the
increment in weight. Multiplication acts on the left, hence the raw
series is evaluated in the opposite ring.
-/
namespace UnitDistance.Ihara.Three.Operators
open UnitDistance.BinaryTower.Slope
open MulOpposite Finset
set_option autoImplicit false
noncomputable section

variable {B V : Type} [Ring B] [AddCommGroup V] [Module B V] (x : ℕ → B)

abbrev P := series (fun i => op (x i))

def q (a u : ℕ) := unop (value (P x) a u)

def entry (a v u : ℕ) := ∑ h ∈ range (a+1), if bit h v then q x (a-h) u else 0

def T (a : ℕ) : (ℕ → V) →+ (ℕ → V) where
  toFun z n := ∑ v ∈ range (n+1), entry x a v (n-v) • z v
  map_zero' := by ext; simp
  map_add' z t := by ext; simp only [Pi.add_apply,smul_add,sum_add_distrib]

theorem T_apply (a : ℕ) (z : ℕ → V) (n : ℕ) :
    T x a z n = ∑ v ∈ range (n+1), entry x a v (n-v) • z v := rfl

theorem entry_zero (a u : ℕ) : entry x a 0 u = q x a u := by
  rw [entry,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp [bit]
  intro h _ hh
  simp [bit,Ne.symm hh]

theorem q_index_zero (u : ℕ) : q x 0 u = if u = 0 then 1 else 0 := by
  rw [q,value,flow_zero,PowerSeries.coeff_one]
  split <;> rfl

theorem T_one (a n : ℕ) : T x a (fun v => if v = 0 then (1:B) else 0) n = q x a n := by
  rw [T_apply,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp [entry_zero]
  intro v _ hv
  simp [hv]

theorem T_apply_mul (a : ℕ) (z : ℕ → B) (n : ℕ) :
    T x a z n = ∑ v ∈ range (n+1), entry x a v (n-v) * z v := rfl

variable [CharP B 2]

theorem q_zero {a : ℕ} (ha : 0 < a) : q x a 0 = 0 := by
  rw [q,P,qc_value _ ha,qc_zero,unop_zero]

theorem entry_diag (a v : ℕ) : entry x a v 0 = if bit a v then 1 else 0 := by
  rw [entry,sum_eq_single_of_mem a (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [Nat.sub_self,q_index_zero,if_pos rfl]
  intro h hh hne
  rw [mem_range] at hh
  rw [q_zero x (by omega : 0 < a-h),ite_self]

theorem T_split (a : ℕ) (z : ℕ → V) (n : ℕ) :
    T x a z n = (∑ v ∈ range n, entry x a v (n-v) • z v) + if bit a n then z n else 0 := by
  rw [T_apply,sum_range_succ,Nat.sub_self,entry_diag]
  split <;> simp

end
end UnitDistance.Ihara.Three.Operators
