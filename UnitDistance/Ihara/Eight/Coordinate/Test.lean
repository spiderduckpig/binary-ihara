module

public import Mathlib.Data.List.Basic

@[expose] public section

/-! A finite cancellation test for binary coefficient readings.
The first and last pieces of every probe run through all contexts
which could contribute to a reading, since the shortest template word
has length at least four. Repetitions in either list count with parity. -/

namespace UnitDistance.Ihara.Eight.Coordinate
set_option autoImplicit false

def part (F : List (List ℕ)) (a b w : List ℕ) : ℕ :=
  if a.length + b.length ≤ w.length ∧ w.take a.length = a ∧ w.drop (w.length-b.length) = b
  then F.count ((w.drop a.length).take (w.length-(a.length+b.length))) else 0

def cancel (W F : List (List ℕ)) (d : ℕ) : Prop :=
  ∀ w ∈ W, ∀ i ∈ List.range (d+1-4), ∀ j ∈ List.range (d-i+1-4),
    (W.map (part F (w.take i) (w.drop (d-j)))).sum % 2 = 0

instance (W F : List (List ℕ)) (d : ℕ) : Decidable (cancel W F d) := by
  unfold cancel
  infer_instance

end UnitDistance.Ihara.Eight.Coordinate
