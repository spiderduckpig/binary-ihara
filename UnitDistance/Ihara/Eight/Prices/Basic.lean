module

public import UnitDistance.Ihara.Eight.Prices.A

@[expose] public section

/-! Scalar bounds for the 22 primitive slots and the binary cut.
The three successive groups of rows recur ten degrees higher. -/

namespace UnitDistance.Ihara.Eight.Prices
open Finset
set_option autoImplicit false

def t : ℚ := 22/51

def h (x : ℚ) : ℚ := (1+x)*(1+x^2)

def H (x : ℚ) (v : ℕ) : ℚ :=
  ∏ i ∈ range (Eight.count v), (1+x^Eight.degree i)

def η (x : ℚ) (q : ℕ) : ℚ :=
  1/h x + ∑ v ∈ range (q-1), x^(v+1)/H x v

def u (x : ℚ) : ℕ → ℚ
  | 0 => x*((1-x)/A x+x/h x)
  | k+1 => 1/h x + (∑ v ∈ range k, x^(2*v+2)/H x v) + x^(2*k+3)/H x k

def cstar (x : ℚ) : ℚ := 1 - (1-x)*x^3/h x

def V (x : ℚ) (g : ℕ) : ℚ :=
  cstar x + ∑ a ∈ range g, x^(a+2)*u x (g-1-a)

def initialPrice (x : ℚ) : ℚ :=
  ∑ j ∈ range 10, x^(j+4)*u x (9-j)

def periodPrice (x : ℚ) : ℚ :=
  x^11*V x 3 + x^13*V x 1 + x^13*V x 9

def price (x : ℚ) : ℚ := initialPrice x + periodPrice x/(1-x^10)

def R : ℚ := price t

theorem t_pos : 0 < t := by decide +kernel
theorem t_lt : t < 1 := by decide +kernel

theorem η_one (x : ℚ) : η x 1 = 1/h x := by simp [η]

theorem η_step (x : ℚ) (q : ℕ) :
    η x (q+2) = η x (q+1) + x^(q+1)/H x q := by
  simp only [η, Nat.add_sub_cancel, Nat.succ_sub_one, sum_range_succ, add_assoc]

theorem u_zero (x : ℚ) : u x 0 = x*((1-x)/A x+x/h x) := rfl

theorem u_succ (x : ℚ) (k : ℕ) :
    u x (k+1) = 1/h x + (∑ v ∈ range k, x^(2*v+2)/H x v) + x^(2*k+3)/H x k := rfl

end UnitDistance.Ihara.Eight.Prices
