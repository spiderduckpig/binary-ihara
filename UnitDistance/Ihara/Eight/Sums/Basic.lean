module

public import UnitDistance.Ihara.Eight.Code
public import UnitDistance.Ihara.Eight.Prices.Basic

@[expose] public section

/-!
# Price of a single equation

The first ten rows and all positive offsets use the companion estimate.
Offset zero in a periodic group uses the anchor estimate. The two rows
at a common denominator level need not have the same price.
-/

namespace UnitDistance.Ihara.Eight
open Prices
set_option autoImplicit false

def Code.price (c : Code) : ℚ :=
  t ^ Code.shift c * (if Code.anchor c then cstar t else u t (Code.p c))

def rowPrice (j m : ℕ) : ℚ := Code.price (typeIndex j m)

theorem rowPrice_anchor {j m : ℕ} (ha : Code.anchor (typeIndex j m) = true) :
    rowPrice j m = t ^ Code.shift (typeIndex j m) * cstar t := by
  rw [rowPrice,Code.price,ite_eq_left ha]

theorem rowPrice_companion {j m : ℕ} (ha : Code.anchor (typeIndex j m) = false) :
    rowPrice j m = t ^ Code.shift (typeIndex j m) * u t (Code.p (typeIndex j m)) := by
  simp [rowPrice,Code.price,ha]

theorem Code.price_initial (j : Fin 10) :
    Code.price (.inl j) = t^(j.val+4) * u t (9-j.val) := rfl

theorem Code.price_anchor (n : ℕ) (b : Fin 3) :
    Code.price (.inr (n,b,0)) = t^(10*n+d b) * cstar t := rfl

theorem Code.price_companion (n : ℕ) (b : Fin 3) (a : ℕ) :
    Code.price (.inr (n,b,a+1)) =
      t^(10*n+d b) * (t^(a+2) * u t (gap b-1-a)) := by
  change t^(10*n+d b+(a+2)) * u t (gap b-(a+1)) = _
  rw [show gap b-(a+1) = gap b-1-a by omega,pow_add,mul_assoc]

end UnitDistance.Ihara.Eight
