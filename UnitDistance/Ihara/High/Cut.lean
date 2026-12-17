module

public import UnitDistance.BinaryTower.Series

@[expose] public section

/-!
# Breaks strictly between two and three

Retain the even ratio four and every admissible odd numerator. A
numerator's copies of the leading bit count separately, even when the
ordinary binary expansion would carry them into a higher position.
-/
namespace UnitDistance.Ihara.High
open UnitDistance.BinaryTower (ones)
set_option autoImplicit false

structure Cut where
  a : ℕ
  b : ℕ
  den : 0 < b
  lo : 2*b < a
  hi : a < 3*b
  deriving DecidableEq

def weight (j m : ℕ) : ℕ := m / 2^j + ones (m % 2^j)

def label (C : Cut) (L j m : ℕ) : Prop :=
  (j = 0 ∧ m = 4) ∨
  (0 < j ∧ m%2 = 1 ∧ C.a*2^j < C.b*m ∧ C.b*m ≤ C.a*(2^j+1) ∧ weight j m ≤ L)

instance (C : Cut) (L j m : ℕ) : Decidable (label C L j m) := by
  unfold label
  infer_instance

def cutA : Cut := ⟨37,15,by decide,by decide,by decide⟩
def cutB : Cut := ⟨8,3,by decide,by decide,by decide⟩
def t : ℚ := 337/1000

theorem t_pos : 0 < t := by decide +kernel
theorem t_lt : t < 1 := by decide +kernel

theorem even (C : Cut) (L : ℕ) : label C L 0 4 := .inl ⟨rfl,rfl⟩

theorem label_pos {C : Cut} {L j m : ℕ} (h : label C L j m) : 0 < m := by
  rcases h with ⟨_,rfl⟩ | ⟨_,h,_⟩ <;> omega

theorem label_mono {C : Cut} {L N j m : ℕ} (hl : N ≤ L) (h : label C N j m) :
    label C L j m := by
  rcases h with h | ⟨hj,ho,h₁,h₂,hw⟩
  · exact .inl h
  · exact .inr ⟨hj,ho,h₁,h₂,hw.trans hl⟩

theorem deep_label {C : Cut} {L N j m : ℕ} (h : label C L j m) (hn : ¬ label C N j m) :
    N+1 ≤ weight j m := by
  rcases h with h | ⟨hj,ho,h₁,h₂,_⟩
  · exact False.elim (hn (.inl h))
  exact Nat.lt_of_not_ge fun hw => hn (.inr ⟨hj,ho,h₁,h₂,hw⟩)

end UnitDistance.Ihara.High
