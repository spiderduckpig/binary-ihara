module

public import UnitDistance.Ihara.Eight.Data

@[expose] public section

/-! The binary coefficient readings needed for the twenty-two directions. -/
namespace UnitDistance.Ihara.Eight
open UnitDistance.BinaryTower Presentation
open Three (Flag seq)
set_option autoImplicit false
noncomputable section

theorem Adapted.initial {K B : Type} [Field K] [Ring B] [Algebra K B] {F : Flag K B}
    {T : Delays.Frame F} {a b c d e : B} (h : Adapted T a b c d e) :
    Finset.range 22 ⊆ T.S :=
  fun i hi => h.mem i (Finset.mem_range.mp hi)

namespace Symbols

/-- A binary coefficient functional per slot, defined on the free algebra
and descending through both the relation ideal and the next filtration step. -/
def Readings (B : Set (Free (Fin 8))) (n : ℕ) : Prop :=
  ∀ i < 22, ∃ l : Free (Fin 8) →ₗ[k] k, Presentation.ideal B ≤ LinearMap.ker l ∧
    level X (degree i+1) ≤ LinearMap.ker l ∧
    ∀ j < 22, l (slot (seq X n 0) (seq X n 1) (seq X n 6) (seq X n 5) (seq X n 4) j) =
      if i = j then 1 else 0

end Symbols
end
end UnitDistance.Ihara.Eight
