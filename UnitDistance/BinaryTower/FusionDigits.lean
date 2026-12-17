module

public import UnitDistance.BinaryTower.FusionProduct

@[expose] public section

/-! Coefficient bounds and the first-order part of the product.
The correction to each prescribed power of two is quadratic. -/
namespace UnitDistance.BinaryTower.Slope.Fusion
open PowerSeries Finset Trace.Raw Weights
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
variable {R : Type*} [Ring R] [CharP R 2]
    {W : ℕ → AddSubgroup R} {x y : ℕ → R} {C : Cut} {L : ℕ}

def entry (x y : ℕ → R) (b : ℕ) := coeff b (product x y).val
def source (x y : ℕ → R) (i : ℕ) := entry x y (2^i)

theorem entry_sum (x y : ℕ → R) (b : ℕ) :
    entry x y b = ∑ ij ∈ antidiagonal b, pc x ij.1 * pc y ij.2 := by
  change coeff b ((series x).val * (series y).val) = _
  simp only [coeff_mul,pc_coeff]

theorem entry_zero (x y : ℕ → R) : entry x y 0 = 1 := by
  simp [entry_sum,pc_zero]

theorem entry_pieces (x y : ℕ → R) {b : ℕ} (hb : 0 < b) :
    entry x y b = pc x b + pc y b +
      ∑ i ∈ range b, if i = 0 then 0 else pc x i * pc y (b-i) := by
  rw [entry_sum,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ]
  simp only [Nat.sub_self,pc_zero,mul_one]
  have he : (∑ i ∈ range b, pc x i * pc y (b-i)) =
      pc y b + ∑ i ∈ range b, if i = 0 then 0 else pc x i * pc y (b-i) := by
    have hz : (∑ i ∈ range b, if i=0 then pc y b else 0) = pc y b := by
      simp [hb]
    conv => rhs; lhs; rw [← hz]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i=0 <;> simp [hi,pc_zero]
  rw [he]
  abel

variable (gx : Weights W x) (gy : Weights W y)
include gx gy

theorem entry_digits (b : ℕ) : entry x y b ∈ W (ones b) := by
  rw [entry_sum]
  apply AddSubgroup.sum_mem
  intro ij hij
  rw [← mem_antidiagonal.mp hij]
  exact gx.anti (ones_add _ _) (gx.mul (gx.both ij.1).1 (gy.both ij.2).1)

theorem preserves : Weights W (source x y) where
  unit := gx.unit
  anti := gx.anti
  mul := gx.mul
  letters i := by
    have ht := entry_digits gx gy (2^i)
    rwa [ones_power] at ht

theorem first (i : ℕ) : source x y i - (x i + y i) ∈ W 2 := by
  rw [source,entry_pieces _ _ (by positivity),pc_power,pc_power,add_sub_cancel_left]
  apply AddSubgroup.sum_mem
  intro j hj
  split
  · exact AddSubgroup.zero_mem _
  next h =>
    have := mem_range.mp hj
    exact gx.mul (gx.anti (ones_pos (by omega : 0 < j)) (gx.both _).1)
      (gx.anti (ones_pos (by omega : 0 < 2^i-j)) (gy.both _).1)

theorem digits (h : separate x y) (a b : ℕ) :
    value (product x y) a b ∈ W (ones b) := by
  rw [value_product h]
  apply AddSubgroup.sum_mem
  intro ij _
  apply AddSubgroup.sum_mem
  intro pq hpq
  rw [← mem_antidiagonal.mp hpq]
  exact gx.anti (ones_add _ _) (gx.mul (gx.digits ij.1 pq.1) (gy.digits ij.2 pq.2))

end
end UnitDistance.BinaryTower.Slope.Fusion
