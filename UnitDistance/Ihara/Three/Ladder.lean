module

public import UnitDistance.Ihara.Three.Flags

@[expose] public section

/-!
# Nested products for the degree-seven place

After the first position each letter supplies its square and the
commutator with the square of its predecessor.
-/

namespace UnitDistance.Ihara.Three
noncomputable section
set_option autoImplicit false

variable {k B : Type} [Field k] [Ring B] [Algebra k B]

def extended (F : Flag k B) (a b c : B) : Flag k B :=
  pair F b c ⊔ ideal F 3 (Z a b)

def nested (F : Flag k B) (a : B) (z : ℕ → B) : ℕ → Flag k B
  | 0 => F
  | 1 => ideal F 1 (z 0)
  | q+2 => right F (nested F (z 0) (tail z) (q+1) ⊔
      ideal F 2 (z 0 ^ 2) ⊔ ideal F 3 (Z a (z 0))) 1 (z 0)

def ladder (F : Flag k B) (z : ℕ → B) : ℕ → Flag k B
  | 0 => F
  | 1 => ideal F 1 (z 0)
  | q+2 => right F (nested F (z 0) (tail z) (q+1) ⊔ ideal F 2 (z 0 ^ 2)) 1 (z 0)

def initialZ (z : ℕ → B) (r : ℕ) := Z (z (r-1)) (z r) * initialP z (r+1)

def cut : High.Cut := ⟨2456,819,by decide,by decide,by decide⟩

end
end UnitDistance.Ihara.Three
