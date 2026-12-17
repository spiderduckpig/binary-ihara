module

public import UnitDistance.Ihara.Three.Ladder

@[expose] public section

/-! Rows in the interval between the upper break and three. -/

namespace UnitDistance.Ihara.Three
set_option autoImplicit false

def extraCost (j m : ℕ) : ℕ :=
  if cut.a * 2^j < cut.b * (m-1) then High.weight j (m-3)+3 else High.weight j m

def extraLabel (L j m : ℕ) : Prop := High.label cut L j m ∧ m < 3*2^j

abbrev ExtraLabel (L : ℕ) := {a : ℕ × ℕ // extraLabel L a.1 a.2}

abbrev LowerSlot (L : ℕ) := Fin 7 × ExtraLabel L

noncomputable def lowerColumn {B : Type} [Ring B] [Algebra (ZMod 2) B] (L r : ℕ)
    (x : Fin 8 → B) (c : LowerSlot L) :=
  translate 6 L r x c.1.val c.2.val.1 c.2.val.2

end UnitDistance.Ihara.Three
