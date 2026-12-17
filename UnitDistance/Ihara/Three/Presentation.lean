module

public import UnitDistance.Ihara.High.Cycling
public import UnitDistance.Ihara.Ranks.Derivative

@[expose] public section

/-!
# The reversed Taylor presentation at a variable upper break

The index denotes the denominator exponent of the last term of
3 + 2⁻ʲ. At precision L a break 3 − 2⁻ᴸ gives exactly the required
finite list of equations. Reversing products makes all row operations
left linear in the evaluated algebra.
-/

namespace UnitDistance.Ihara.Three
open UnitDistance.BinaryTower.Presentation
open UnitDistance.BinaryTower.Presentation.Cycling (equation)
open scoped TensorProduct Classical
noncomputable section
set_option autoImplicit false

def near (L : ℕ) : High.Cut :=
  let d := 2^(L+1)
  have hd : 1 < d := Nat.one_lt_two_pow (by omega)
  ⟨3*d-1,d,by omega,by omega,by omega⟩

def num (j : ℕ) : ℕ := 3*2^j + 1

def rev {ι : Type} (p : Free ι) : Free ι :=
  MulOpposite.unop (eval (fun i => MulOpposite.op (X i)) p)

def constraints (d : ℕ) (C : High.Cut) (L H : ℕ) : Set (Free (Fin (d+2))) :=
  rev '' High.Cycling.constraints d C L H

abbrev Space (M : Type) [Field M] [Algebra k M] (d : ℕ) (C : High.Cut) (m r : ℕ) :=
  M ⊗[k] AlgebraOf (constraints d C m (2^r))

abbrev singleLetter (M : Type) [Field M] [Algebra k M] (d : ℕ) (C : High.Cut) (m r : ℕ)
    (i : Fin (d+2)) : Space M d C m r :=
  (1:M) ⊗ₜ[k] gen (constraints d C m (2^r)) i

def translate {B : Type} [Ring B] [Algebra k B]
    (d L r : ℕ) (x : Fin (d+2) → B) (s j m : ℕ) :=
  Ranks.D x (rev (equation d X (2^r) L s j m))

abbrev Slot (d L : ℕ) := Fin (d+1) × Fin (L+2)

def column {B : Type} [Ring B] [Algebra k B] (d L r : ℕ)
    (x : Fin (d+2) → B) (c : Slot d L) :=
  translate d L r x c.1.val c.2.val (num c.2.val)

end
end UnitDistance.Ihara.Three
