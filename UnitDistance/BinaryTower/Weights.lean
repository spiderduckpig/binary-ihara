module

public import UnitDistance.BinaryTower.Series

@[expose] public section

/-!
# Costs of all the nonintegral equations for the eight-mark tower

The upper bounds include the entire geometric tail. The small lists below
are used only for giving discounts to specific equations.
-/

namespace UnitDistance.BinaryTower
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

theorem test_pos : 0 < test := by decide +kernel
theorem test_lt : test < 1 := by decide +kernel

theorem series_A_bounds :
    126630241 / 10^10 < cutA.total test ∧ cutA.total test < 126630242 / 10^10 :=
  by decide +kernel

theorem series_B_bounds :
    92494121 / 10^10 < cutB.total test ∧ cutB.total test < 92494122 / 10^10 :=
  by decide +kernel

def Cut.early (C : Cut) : List (ℕ × ℕ) :=
  (List.range C.period).filterMap fun n =>
    let k := 2^(n+1)
    let m := C.first k
    if C.b * m ≤ C.a * (k+1) ∧ ones m ≤ 7 then some (n+1,m) else none

theorem early_A : cutA.early =
    [(2,7), (3,13), (4,25), (6,99), (8,395), (9,789), (11,3155), (12,6309), (13,12619)] :=
  by decide +kernel

theorem early_B : cutB.early =
    [(2,7), (3,13), (5,51), (6,101), (8,403), (10,1611), (11,3221), (12,6443)] :=
  by decide +kernel

def Cut.firstBound (C : Cut) : Bool :=
  (List.range C.period).all fun n => decide (C.weight test n ≤ test^3)

theorem A_firstBound : cutA.firstBound = true := by decide +kernel
theorem B_firstBound : cutB.firstBound = true := by decide +kernel

theorem Cut.every_weight (C : Cut) (h : C.firstBound = true) (n : ℕ) :
    C.weight test n ≤ test^3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < C.period
    · have hl := List.all_eq_true.mp h n (List.mem_range.mpr hn)
      exact of_decide_eq_true hl
    · have hp := C.len
      have hs := ih (n-C.period) (by omega)
      have he := C.weight_shift test (n-C.period)
      rw [Nat.sub_add_cancel (by omega : C.period ≤ n)] at he
      rw [he]
      exact (mul_le_mul_of_nonneg_left hs (pow_nonneg test_pos.le _)).trans
        (mul_le_of_le_one_left (pow_nonneg test_pos.le _)
          (pow_le_one₀ test_pos.le test_lt.le))

theorem Cut.early_iff (C : Cut) (h : C.firstBound = true) (hg : 5 ≤ C.gain)
    (n m : ℕ) :
    (n+1,m) ∈ C.early ↔
    m % 2 = 1 ∧ C.a * 2^(n+1) < C.b * m ∧ C.b * m ≤ C.a * (2^(n+1)+1) ∧ ones m ≤ 7 := by
  constructor
  · intro mem
    obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp mem
    dsimp only at hi
    split at hi
    next he =>
      simp only [Option.some.injEq, Prod.mk.injEq, Nat.succ.injEq] at hi
      obtain ⟨rfl,rfl⟩ := hi
      exact ⟨(C.first_spec _).1, (C.first_spec _).2.1, he.1, he.2⟩
    next => contradiction
  · rintro ⟨hm,h₁,h₂,h₃⟩
    have he := C.first_unique _ _ hm h₁ (by
      have hh := C.hi
      rw [Nat.mul_succ] at h₂
      omega)
    subst m
    have hn : n < C.period := by
      by_contra! hn
      have hw : C.weight test n = test ^ ones (C.first (2^(n+1))) := by
        simp [weight, h₂]
      have hu := C.weight_shift test (n-C.period)
      rw [Nat.sub_add_cancel hn, hw] at hu
      have hle : test ^ ones (C.first (2^(n+1))) ≤ test ^ (C.gain+3) := by
        rw [hu, pow_add]
        exact mul_le_mul_of_nonneg_left (C.every_weight h _) (pow_nonneg test_pos.le _)
      exact (pow_lt_pow_right_of_lt_one₀ test_pos test_lt (by omega :
        ones (C.first (2^(n+1))) < C.gain+3)).not_ge hle
    exact List.mem_filterMap.mpr ⟨n, List.mem_range.mpr hn, by simp [h₂,h₃]⟩

end UnitDistance.BinaryTower
