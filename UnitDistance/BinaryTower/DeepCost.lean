module

public import UnitDistance.BinaryTower.CycleBoundary

@[expose] public section

/-! The entire contribution of any added rows of high degree is
bounded by the tail of the free module. -/
namespace UnitDistance.BinaryTower.SixGrowth
open Module Submodule GroupAugmentation Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable (P : Plan)

variable (G : Type) [Group G] [Fintype G]

theorem W_anti : Antitone (W G) := by
  intro i j hij v hv a ha
  exact power_antitone k G hij (hv a ha)

theorem too_deep {i j : ℕ} (h : i ≤ j) : seen (W G) (W G j) i = 0 := by
  have he := seen_rank (W G) (W G j) i
  rw [inf_eq_left.mpr (W_anti G h)] at he
  linarith only [he]

theorem zero_deep (n : ℕ) : cost P (W G) (W G n) n = 0 := by
  have he : (∑ i ∈ range n, (P.t:ℝ)^i * seen (W G) (W G n) i) = 0 :=
    sum_eq_zero (fun i hi => by rw [too_deep G (mem_range.mp hi).le,mul_zero])
  rw [cost,weighted,he,too_deep G le_rfl,mul_zero,mul_zero,add_zero]

theorem difference_deep {n i : ℕ} (h : n ≤ i) :
    seen (W G) (W G n) (i+1) - seen (W G) (W G n) i =
      12 * (layer G i : ℝ) := by
  have h₀ := seen_rank (W G) (W G n) i
  have h₁ := seen_rank (W G) (W G n) (i+1)
  rw [inf_eq_right.mpr (W_anti G h),W_rank,W_rank] at h₀
  rw [inf_eq_right.mpr (W_anti G (Nat.le_succ_of_le h)),W_rank,W_rank] at h₁
  push_cast at h₀ h₁
  rw [rank_delta]
  linarith only [h₀,h₁]

theorem deep (n M : ℕ) : cost P (W G) (W G n) (n+M) = residual P G n M := by
  induction M with
  | zero => simp [zero_deep,residual]
  | succ M ih =>
    unfold cost residual at ih ⊢
    rw [Nat.add_succ,weight_step,ih,difference_deep G (by omega),sum_range_succ,pow_succ]
    ring

theorem deep_le {n M : ℕ} (hn : n ≤ M) :
    cost P (W G) (W G n) M ≤ residual P G n M := by
  conv => lhs; arg 4; rw [← Nat.add_sub_of_le hn]
  rw [deep,residual,residual]
  have ht := (Rat.cast_pos (K:=ℝ)).mpr P.pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
    (fun _ _ _ => by positivity)

end
end UnitDistance.BinaryTower.SixGrowth
