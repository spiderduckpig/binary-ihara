module

public import UnitDistance.BinaryTower.KernelRank

@[expose] public section

/-! Geometric decay for the weight of the leading kernel. -/
namespace UnitDistance.BinaryTower.SixGrowth
open Module GroupAugmentation LinearMap Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable (P : Plan)

variable {G : Type} [Group G] [Fintype G] {a : ℕ → A k G} {r j : ℕ}

theorem kernel_step (h : Independent a r) (hj : j < r) (M : ℕ) :
    kernel_mass P a (j+1) M ≤ (P.t:ℝ)/(1+(P.t:ℝ)) * kernel_mass P a j M := by
  have ht := (Rat.cast_pos (K:=ℝ)).mpr P.pos
  have hu : (P.t:ℝ) * kernel_mass P a (j+1) M + kernel_mass P a (j+1) (M+1) ≤
      (P.t:ℝ) * kernel_mass P a j M := by
    unfold kernel_mass
    rw [sum_range_succ' (n:=M) (f:=fun n => b a (j+1) n * (P.t:ℝ)^n),b_zero h hj,
      zero_mul,add_zero,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    have hh := mul_le_mul_of_nonneg_right (b_pair h hj n) (by positivity : 0 ≤ (P.t:ℝ)^(n+1))
    rw [pow_succ] at hh ⊢
    linarith only [hh]
  have hl : kernel_mass P a (j+1) M ≤ kernel_mass P a (j+1) (M+1) := by
    unfold kernel_mass
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (mul_nonneg (b_nonneg h hj _) (by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hu,hl]

theorem kernel_upper (h : Independent a r) (hj : j ≤ r) (M : ℕ) :
    kernel_mass P a j M ≤ ((P.t:ℝ)/(1+(P.t:ℝ)))^j * hilbert P G M := by
  induction j with
  | zero => simp [kernel_mass,hilbert,b_start]
  | succ j ih =>
    have ht := (Rat.cast_pos (K:=ℝ)).mpr P.pos
    rw [pow_succ',mul_assoc]
    exact (kernel_step P h hj M).trans (mul_le_mul_of_nonneg_left
      (ih (Nat.le_of_succ_le hj)) (by positivity))

end
end UnitDistance.BinaryTower.SixGrowth
