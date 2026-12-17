module

public import UnitDistance.Ihara.High.Cut
public import UnitDistance.BinaryTower.Anchors

@[expose] public section

/-!
# Equations at a single scale for breaks between two and three

The even equation occurs at ratio four. For an odd numerator only
its capped binary weight determines whether a constraint is needed.
-/
namespace UnitDistance.Ihara.High
open UnitDistance.BinaryTower.Slope (atScale)
open UnitDistance.BinaryTower.Slope.Weights (shiftLetters)
set_option autoImplicit false

structure Anchors {R : Type*} [Ring R] (C : Cut) (x : ℕ → R) (L : ℕ) : Prop where
  fourth : ∀ i, atScale (shiftLetters x i) L 0 4 = 0
  sparse : ∀ i j m, 0 < j → m%2=1 → C.a*2^j < C.b*m → C.b*m ≤ C.a*(2^j+1) →
    weight j m ≤ L → atScale (shiftLetters x i) L j m = 0

end UnitDistance.Ihara.High
