module

public import UnitDistance.Ihara.Three.Flags
public import UnitDistance.Ihara.Delays.Frame

@[expose] public section

/-! The twelve prescribed primitive directions for a consecutive triple. -/
namespace UnitDistance.Ihara.Three.Symbols
set_option autoImplicit false
noncomputable section

def degree : ℕ → ℕ
  | 0 | 1 | 2 => 1
  | 3 | 4 | 5 => 2
  | 6 => 3
  | 7 => 4
  | 8 => 2
  | 9 | 10 => 4
  | 11 => 3
  | _ => 1

variable {K B : Type} [Field K] [Ring B] [Algebra K B] {F : Flag K B}

def slot (a b c : B) : ℕ → B
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => a^2
  | 4 => b^2
  | 5 => c^2
  | 6 => bracket c (b^2)
  | 7 => bracket (c^2) (b^2)
  | 8 => bracket c b
  | 9 => W a b
  | 10 => bracket c (Z a b)
  | 11 => Z a b
  | _ => 0

structure Adapted (T : Delays.Frame F) (a b c : B) : Prop where
  mem : ∀ i < 12, i ∈ T.S
  weight : ∀ i < 12, T.w i = degree i
  fixed : ∀ i < 12, T.y i = slot a b c i
  bracketW : bracket c (W a b) ∈ F 6 ⊔ Submodule.span K
    {z | ∃ i ∈ T.S, T.w i = 5 ∧ z = T.y i}

theorem Adapted.initial {T : Delays.Frame F} {a b c : B} (h : Adapted T a b c) :
    Finset.range 12 ⊆ T.S :=
  fun i hi => h.mem i (Finset.mem_range.mp hi)

end
end UnitDistance.Ihara.Three.Symbols
