module

public import UnitDistance.BinaryTower.Lucas

@[expose] public section

/-!
# Multiplicative Taylor operators on noncommutative power series

D a selects the coefficient of u^a after substituting s(1+u) for s.
Vandermonde proves the product rule. No commutation between coefficients
of the two factors is used.
-/
namespace UnitDistance.BinaryTower.Slope
open PowerSeries Finset
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

variable {R : Type*} [Ring R]

def D (a : ℕ) (P : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun i => i.choose a • coeff i P

theorem D_coeff (a b : ℕ) (P : PowerSeries R) : coeff b (D a P) = b.choose a • coeff b P :=
  coeff_mk _ _

theorem D_zero (P : PowerSeries R) : D 0 P = P := by
  ext b
  simp [D_coeff]

theorem D_mul (a : ℕ) (P H : PowerSeries R) :
    D a (P*H) = ∑ ij ∈ antidiagonal a, D ij.1 P * D ij.2 H := by
  apply PowerSeries.ext
  intro b
  simp only [D_coeff,coeff_mul,smul_sum,map_sum]
  rw [sum_comm (s:=antidiagonal a)]
  refine sum_congr rfl (fun p hp => ?_)
  have he : p.1+p.2=b := mem_antidiagonal.mp hp
  rw [← he,Nat.add_choose_eq,sum_smul]
  refine sum_congr rfl (fun j _ => ?_)
  rw [mul_smul,smul_mul_assoc,mul_smul_comm]

variable [CharP R 2]

theorem D_bit (a b : ℕ) (P : PowerSeries R) :
    coeff b (D a P) = if bit a b then coeff b P else 0 := by
  rw [D_coeff,nsmul_eq_mul,choose_eq,ite_mul,one_mul,zero_mul]

theorem D_idem (a : ℕ) (P : PowerSeries R) : D a (D a P) = D a P := by
  apply PowerSeries.ext
  intro b
  simp only [D_bit]
  split <;> rfl

theorem D_disjoint {a c : ℕ} (h : c &&& a = 0) (P : PowerSeries R) :
    D c (D a P) = D (a+c) P := by
  apply PowerSeries.ext
  intro b
  have he := bit_add ((Nat.and_comm a c).trans h) b
  simp only [D_bit]
  split_ifs <;> tauto

end
end UnitDistance.BinaryTower.Slope
