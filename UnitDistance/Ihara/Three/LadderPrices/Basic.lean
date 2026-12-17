module

public import UnitDistance.Ihara.Three.Prices.Basic

@[expose] public section

/-! Hilbert series ratios for the seven primitive bounds and nested products. -/

namespace UnitDistance.Ihara.Three.LadderPrices
open Finset
set_option autoImplicit false

export UnitDistance.Ihara.Three.Prices (t h H α β t_pos t_lt)

def D (x : ℚ) : ℚ := H x*(1+x^3)*(1+x^4)
def γ (x : ℚ) : ℚ := 1 / D x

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

def factor : ℚ := 1 - (1-t)*(∑ q ∈ range 9, t^q*p t (q+1))
def R : ℚ := t^4/(1-t)*factor

/-- The two primary rows and their companions, repeated every ten degrees. -/
def U : ℚ := (1+t^2)*(t^12+t^13)/(1-t^10) + t^15/(1-t)

end UnitDistance.Ihara.Three.LadderPrices
