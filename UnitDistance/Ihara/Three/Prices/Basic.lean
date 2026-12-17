module

public import Mathlib.Tactic

@[expose] public section

/-! Hilbert series ratios for the three initial spaces and the delayed ideals. -/

namespace UnitDistance.Ihara.Three.Prices
open Finset
set_option autoImplicit false

def t : ℚ := 22/51

def h (x : ℚ) : ℚ := (1+x)*(1+x^2)
def H (x : ℚ) : ℚ := h x*(1+x^2)*(1+x^3)*(1+x^4)
def D (x : ℚ) : ℚ := (1+x)*(1+x^2)^2

def α (x : ℚ) : ℚ := 1 - 1/h x
def β (x : ℚ) : ℚ := 1/H x
def γ (x : ℚ) : ℚ := (1 - x^3/(1+x^3)*(1 - 1/D x))/H x

/-- The normalized lower bound after each delay step. -/
def p (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => α x
  | 2 => α x - x*β x
  | q+3 => (α x - x*β x) - x*(x*γ x + (α x - x*β x) - p x (q+2))

theorem p_zero (x : ℚ) : p x 0 = 1 := rfl
theorem p_one (x : ℚ) : p x 1 = α x := rfl
theorem p_two (x : ℚ) : p x 2 = α x - x*β x := rfl
theorem p_step (x : ℚ) (q : ℕ) :
    p x (q+3) = p x 2 - x*(x*γ x + p x 2 - p x (q+2)) := rfl

theorem t_pos : 0 < t := by decide +kernel
theorem t_lt : t < 1 := by decide +kernel

def factor : ℚ := 1 - (1-t)*(∑ q ∈ range 9, t^q*p t (q+1))
def R : ℚ := t^4/(1-t)*factor

end UnitDistance.Ihara.Three.Prices
