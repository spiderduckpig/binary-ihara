module

public import UnitDistance.Ihara.Different.Bridge
public import UnitDistance.Ihara.Sites.Basic

@[expose] public section

/-! # A wild site on the given Taylor field

Keep the original Galois group as the local quotient. This lets a local
representation be supplied without transporting its domain.
-/

namespace UnitDistance.Ihara.Different
open BinaryTower BinaryTower.Slope.Coordinates BinaryTower.Ramification.Local
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

attribute [local instance] algebra finite galois

variable (R E : Type) [Field R] [Field E] [Finite R] [Algebra (Laurent R) E]
    [FiniteDimensional (Laurent R) E] [IsGalois (Laurent R) E]
    {Z : Cut} (h : Limited (laurentBase R) (E := E) Z)

abbrev model : Sites.Model R where
  E := E
  P := Gal(E/Laurent R)
  σ := (gal R E).symm
  b := 1 + (Z.a : ℚ) / Z.b
  trace := traceBound R E h

@[simp] theorem model_apply (g : Gal(E/Laurent R)) (x : E) :
    (model R E h).σ g x = g x := rfl

@[simp] theorem model_cost : (model R E h).b = 1 + (Z.a : ℚ) / Z.b := rfl

end
end UnitDistance.Ihara.Different
