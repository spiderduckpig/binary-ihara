module

public import UnitDistance.Ihara.High.Cut
public import UnitDistance.BinaryTower.CyclingRing
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

/-!
# Local cyclic presentation for breaks between two and three

The alphabet, clock, translated equation and normalization are unchanged.
The admissible pairs now include the even numerator four and every odd
numerator in the designated interval. Both the residue degree and the
truncation are parameters.
-/
namespace UnitDistance.Ihara.High.Cycling
open UnitDistance.BinaryTower.Presentation
open UnitDistance.BinaryTower.Presentation.Cycling (equation orbit clock)
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 240000
noncomputable section

variable (d : ℕ) (C : High.Cut) (L H : ℕ)

def constraints : Set (Free (Fin (d+2))) :=
  {z | z ∈ level X (L+1) ∨
    ∃ s j m, High.label C L j m ∧ z = equation d X H L s j m}

abbrev D := AlgebraOf (constraints d C L H)
abbrev letters := gen (constraints d C L H)
abbrev F := level (letters d C L H)

instance df : Finite (D d C L H) :=
  finite_quotient _ (n:=L+1) (fun _ h => .inl h)

theorem terminal : F d C L H (L+1) = ⊥ :=
  truncated _ (n:=L+1) (fun _ h => .inl h)

abbrev alphabet (d : ℕ) (C : High.Cut) (m r : ℕ) := orbit (2^r) (letters d C m (2^r))
abbrev tick (d : ℕ) (C : High.Cut) (m r : ℕ) := clock (letters d C m (2^r))

abbrev Space (M : Type) [Field M] [Algebra k M] (d : ℕ) (C : High.Cut) (m r : ℕ) :=
  M ⊗[k] D d C m (2^r)

abbrev singleLetter (M : Type) [Field M] [Algebra k M] (d : ℕ) (C : High.Cut) (m r : ℕ)
    (i : Fin (d+2)) : Space M d C m r := (1:M) ⊗ₜ[k] letters d C m (2^r) i

end
end UnitDistance.Ihara.High.Cycling
