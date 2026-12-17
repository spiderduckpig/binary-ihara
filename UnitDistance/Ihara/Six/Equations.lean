module

public import UnitDistance.Ihara.Six.Point

@[expose] public section

/-!
# Equations for the genus-six curve

Adjoin y²+y = x³+x, then z²+z = rhs(x,y). At the quintic the
polynomial lift x⁸+x³+x agrees with y to second order on one branch.
On the other branch translating z removes the double pole.
-/
namespace UnitDistance.Ihara.Six
open Seed Series LaurentSeries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

section Polynomials
variable {R : Type} [CommRing R]

def ell (x : R) := x^3+x
def den (x : R) := x^5+x^3+1
def top (x : R) := x^9+x^6+x^5+x
def slope (x : R) := x^8+x^4
def lin (x : R) := x^4+x^2
def approxY (x : R) := x^8+ell x

variable [CharP R 2] (x : R)

theorem slope_eq : slope x = (lin x)^2 := by
  rw [lin,add_pow_char (p:=2),← pow_mul,← pow_mul]
  rfl

theorem first_lift : approxY x+x^4 = den x*ell x := by
  unfold approxY den ell
  linear_combination -Code.twice (x^6)

theorem second_lift : (approxY x)^2+approxY x+ell x = (den x)^2*(ell x)^2 := by
  rw [← mul_pow,← first_lift,add_pow_char (p:=2)]
  unfold approxY
  linear_combination Code.twice (ell x)

theorem cancel_top : top x+slope x*approxY x = (den x)^2*(x^6+x) := by
  unfold top slope approxY den ell
  rw [add_pow_char (p:=2),add_pow_char (p:=2)]
  linear_combination Code.twice (x^9) + Code.twice (x^5)

theorem residual (h : den x = 0) : approxY x = x^4 := by
  have he := first_lift x
  rw [h,zero_mul] at he
  linear_combination he - Code.twice (x^4)

theorem root (h : den x = 0) : (x^4)^2+x^4 = ell x := by
  have he := first_lift x
  rw [h,zero_mul,approxY] at he
  linear_combination he - Code.twice (ell x)

end Polynomials

section Rational
variable {K : Type} [Field K]

def rhs (x y : K) := (top x+slope x*y)/(den x)^2

variable [CharP K 2] {x y : K}

theorem shifted_y (h : y^2+y = ell x) :
    (y+approxY x)^2+(y+approxY x) = (den x)^2*(ell x)^2 := by
  rw [add_pow_char (p:=2)]
  linear_combination h + second_lift x

theorem regular_form (hd : den x ≠ 0) (h : y^2+y = ell x)
    (hu : y + approxY x + 1 ≠ 0) :
    rhs x y = (x^6+x)+slope x*(ell x)^2/(y+approxY x+1) := by
  have ha : top x+slope x*y =
      den x^2*(x^6+x)+slope x*(y+approxY x) := by
    linear_combination cancel_top x - slope x * Code.twice (approxY x)
  rw [rhs,ha]
  field_simp
  linear_combination slope x * shifted_y h

theorem translate_rhs (x y : K) :
    rhs x (y+1) = rhs x y + (lin x/den x)^2 := by
  rw [rhs,rhs,div_pow,← slope_eq,← add_div]
  ring

end Rational

section Reduction
variable {R : Type} [Field R] {x y : R⸨X⸩} {a b : R}

theorem red_ell (hx : Red x a) : Red (ell x) (ell a) := (hx.pow 3).add hx
theorem red_den (hx : Red x a) : Red (den x) (den a) :=
  ((hx.pow 5).add (hx.pow 3)).add Red.one
theorem red_lin (hx : Red x a) : Red (lin x) (lin a) := (hx.pow 4).add (hx.pow 2)
theorem red_rhs (hx : Red x a) (hy : Red y b) (hd : den a ≠ 0) :
    Red (rhs x y) (rhs a b) := by
  rw [rhs,rhs,div_eq_mul_inv,div_eq_mul_inv]
  exact (((((hx.pow 9).add (hx.pow 6)).add (hx.pow 5)).add hx).add
    (((hx.pow 8).add (hx.pow 4)).mul hy)).mul (((red_den hx).pow 2).inv (pow_ne_zero _ hd))

end Reduction

structure Fiber (d : ℕ) where
  p : Point
  degree : p.d = d
  y : p.R
  z : p.R
  unit : den p.a ≠ 0
  first : y^2+y = ell p.a
  second : z^2+z = rhs p.a y

structure Quintic where
  p : Point
  degree : p.d = 5
  zero : den p.a = 0
  nonzero : lin p.a ≠ 0

end
end UnitDistance.Ihara.Six
