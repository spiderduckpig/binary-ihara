module

public import UnitDistance.BinaryTower.CyclingCompare
public import UnitDistance.BinaryTower.DirectCuts

/-! The only quadratic constraint is the square, read at the translated
origin. The estimate works at every scale in any filtered ring. -/

@[expose] public section

namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Module Finset
noncomputable section

theorem qc_one_two {R : Type*} [Ring R] (x : ℕ → R) : qc x 1 2 = x 0 * x 0 := by
  have hp : pc x 1 = x 0 := pc_power x 0
  rw [qc_pos x 1 (by decide : 0 < 2),ite_eq_right (by decide),zero_add,resto,sum_range_succ,
    sum_range_succ,sum_range_zero,qc_zero,zero_mul,zero_add,zero_add,qc_diag x (by decide : 0 < 1)]
  exact congrArg₂ (· * ·) hp hp

theorem atScale_square {R : Type*} [Ring R] {W : ℕ → AddSubgroup R} {x : ℕ → R}
    (g : Weights W x) (s L : ℕ) :
    atScale (shiftLetters x s) L 0 2 - x (L+s) * x (L+s) ∈ W 3 := by
  have h := (g.shifted s).scale_many (b:=2) (k:=1) (by decide) (by decide) 1 L
  rw [mul_one,qc_one_two,show shiftLetters (shiftLetters x s) L 0 = x (L+s) by
    simp [shiftLetters]] at h
  exact h

theorem only_square {C : Cut} (h : C.firstBound = true) {L j m : ℕ}
    (hl : label C L j m) (hw : weight j m < 3) : j = 0 ∧ m = 2 := by
  rcases hl with hh | ⟨hj,hm,h₁,h₂,_⟩
  · exact hh
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [weight,ite_eq_right hj.ne'] at hw
  have he := C.first_unique _ _ hm h₁ (by
    have hh := C.hi
    rw [Nat.mul_succ] at h₂
    omega)
  subst m
  have hh : C.weight test n = test ^ ones (C.first (2^(n+1))) := by
    simp [Cut.weight,h₂]
  exact ((pow_lt_pow_right_of_lt_one₀ test_pos test_lt hw).not_ge
    (hh ▸ C.every_weight h n)).elim

theorem only_square8 {L j m : ℕ} (hl : label DirectGrowth.cut8 L j m)
    (hw : weight j m < 3) : j = 0 ∧ m = 2 :=
  only_square DirectGrowth.small_terms.1 hl hw

theorem only_square10 {L j m : ℕ} (hl : label DirectGrowth.cut10 L j m)
    (hw : weight j m < 3) : j = 0 ∧ m = 2 :=
  only_square DirectGrowth.small_terms.2 hl hw

end
end UnitDistance.BinaryTower.Presentation.Cycling
