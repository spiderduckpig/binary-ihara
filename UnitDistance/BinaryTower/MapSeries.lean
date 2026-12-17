module

public import UnitDistance.BinaryTower.Canonical

@[expose] public section

/-! Naturality of the normalized coefficients under change of ring. -/
namespace UnitDistance.BinaryTower.Slope
open Trace.Raw Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

variable {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : ℕ → R)

theorem map_entries (b : ℕ) :
    f (pc x b) = pc (f ∘ x) b ∧ ∀ a, f (qc x a b) = qc (f ∘ x) a b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hb : b = 0
    · subst b
      simp only [pc_zero,qc_zero,map_one,map_zero,and_self,implies_true]
    have hp := Nat.pos_of_ne_zero hb
    have hw (a : ℕ) : f (resto x a b) = resto (f ∘ x) a b := by
      rw [resto,resto,map_sum]
      apply sum_congr rfl
      intro i hi
      by_cases hi0 : i = 0
      · simp [hi0,qc_zero]
      rw [map_mul,(ih i (mem_range.mp hi)).2 a,(ih (b-i) (by omega)).1]
    have he : f (pc x b) = pc (f ∘ x) b := by
      rw [pc_pos x hp,pc_pos _ hp,apply_ite f,hw]
      rfl
    refine ⟨he,fun a => ?_⟩
    rw [qc_pos x a hp,qc_pos _ a hp,map_add,apply_ite f,he,map_zero,hw]

theorem map_pc (b : ℕ) : f (pc x b) = pc (f ∘ x) b := (map_entries f x b).1
theorem map_qc (a b : ℕ) : f (qc x a b) = qc (f ∘ x) a b := (map_entries f x b).2 a

end
end UnitDistance.BinaryTower.Slope
