module

public import UnitDistance.BinaryTower.FilteredCosts

@[expose] public section

/-! Projected rank of the cycle space of a strict augmentation
boundary on the twelve generators. -/
namespace UnitDistance.BinaryTower.SixGrowth
open Module Submodule GroupAugmentation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

variable (P : Plan)

variable (G : Type) [Group G] [Fintype G]

abbrev V := Fin 12 → A k G

def W (n : ℕ) : Submodule k (V G) := Submodule.pi Set.univ (fun _ => power k G n)

def coordinates (n : ℕ) : W G n ≃ₗ[k] (Fin 12 → power k G n) where
  toFun a i := ⟨a.val i,a.property i trivial⟩
  invFun v := ⟨fun i => v i,fun i _ => (v i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem W_rank (n : ℕ) :
    finrank k (W G n) = 12 * finrank k (power k G n) := by
  rw [(coordinates G n).finrank_eq,finrank_pi_fintype]
  simp

theorem W_zero : W G 0 = ⊤ := by
  ext v
  simp [W,Submodule.mem_pi]

def strict (f : V G →ₗ[k] A k G) := ∀ n, (W G n).map f = power k G (n+1)

theorem strict_rank {f : V G →ₗ[k] A k G} (h : strict G f) (n : ℕ) :
    (finrank k (power k G (n+1)) : ℝ) +
      finrank k (LinearMap.ker f ⊓ W G n : Submodule k (V G)) =
      12 * finrank k (power k G n) := by
  have he := rank_map (W G n) f
  rw [h n,W_rank,inf_comm] at he
  exact_mod_cast he

theorem rank_delta (n : ℕ) :
    (layer G n : ℝ) = finrank k (power k G n) - (finrank k (power k G (n+1)) : ℝ) := by
  exact Nat.cast_sub (Submodule.finrank_mono (power_succ_le k G n))

theorem first : (layer G 0 : ℝ) = 1 := by
  have h := (augmentation k G).toLinearMap.finrank_range_add_finrank_ker
  have he : LinearMap.range (augmentation k G).toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro a
    exact ⟨MonoidAlgebra.single 1 a,augmentation_single k G _ _⟩
  rw [he,finrank_top,Module.finrank_self] at h
  rw [layer,power_zero,power_one,finrank_top]
  exact_mod_cast (by omega : finrank k (A k G) - finrank k (LinearMap.ker
    (augmentation k G).toLinearMap) = 1)

theorem seen_zero (U : Submodule k (V G)) : seen (W G) U 0 = 0 := by
  have h := seen_rank (W G) U 0
  rw [W_zero,inf_top_eq] at h
  linarith only [h]

theorem seen_difference {f : V G →ₗ[k] A k G} (h : strict G f) (n : ℕ) :
    seen (W G) (LinearMap.ker f) (n+1) - seen (W G) (LinearMap.ker f) n =
      12 * (layer G n : ℝ) - layer G (n+1) := by
  rw [rank_delta,rank_delta]
  linarith only [strict_rank G h n,strict_rank G h (n+1),
    seen_rank (W G) (LinearMap.ker f) n,seen_rank (W G) (LinearMap.ker f) (n+1)]

theorem H_succ (n : ℕ) : hilbert P G (n+1) = hilbert P G n + (layer G n : ℝ)*(P.t:ℝ)^n := by
  rw [hilbert,hilbert,Finset.sum_range_succ]

theorem cycle_mass {f : V G →ₗ[k] A k G} (h : strict G f) (M : ℕ) :
    cost P (W G) (LinearMap.ker f) M = 1 + 12*(P.t:ℝ)*hilbert P G M - hilbert P G (M+1) := by
  induction M with
  | zero =>
    rw [H_succ,first]
    simp [cost,weighted,hilbert,seen_zero]
  | succ n ih =>
    unfold cost at ih ⊢
    rw [weight_step,seen_difference G h,ih,H_succ P G (n+1),H_succ P G n,pow_succ]
    ring

theorem cycles {f : V G →ₗ[k] A k G} (h : strict G f) {M : ℕ}
    (hg : IsPGroup 2 G) (hn : Nat.card G ≤ M) :
    1 = (1-12*(P.t:ℝ))*hilbert P G M + cost P (W G) (LinearMap.ker f) M := by
  have he : layer G M=0 := by
    rw [layer,power_eq_bot_of_card_le G 2 hg M hn,finrank_bot,Nat.zero_sub]
  rw [cycle_mass P G h,H_succ,he,Nat.cast_zero,zero_mul]
  ring

end
end UnitDistance.BinaryTower.SixGrowth
