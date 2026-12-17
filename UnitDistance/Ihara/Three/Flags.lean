module

public import UnitDistance.Ihara.Three.Presentation
public import UnitDistance.Ihara.Ranks.Dimensions

@[expose] public section

/-!
# Leading coefficient spaces for the degree-seven place

A graded subspace is recorded by its preimages in the filtration.
Thus the zero part at degree n is the entire next filtration step.
The operation of multiplying an initial form on the right includes
the shift by its degree.
-/

namespace UnitDistance.Ihara.Three
open Module Finset
open UnitDistance.BinaryTower.Presentation.Cycling (idx)
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {k B : Type} [Field k] [Ring B] [Algebra k B]

abbrev Flag (k B : Type) [Field k] [Ring B] [Algebra k B] := ℕ → Submodule k B

def Valid (F U : Flag k B) : Prop :=
  ∀ n, F (n+1) ≤ U n ∧ U n ≤ F n

def Left (F U : Flag k B) : Prop :=
  ∀ {i j : ℕ} {x y : B}, x ∈ F i → y ∈ U j → x*y ∈ U (i+j)

def right (F U : Flag k B) (d : ℕ) (x : B) : Flag k B :=
  fun n => F (n+1) ⊔ if d ≤ n then (U (n-d)).map (LinearMap.mulRight k x) else ⊥

abbrev ideal (F : Flag k B) (d : ℕ) (x : B) : Flag k B := right F F d x

def sz (F : Flag k B) (t : ℚ) (m : ℕ) (U : Flag k B) : ℚ :=
  ∑ n ∈ range m, t^n * ((finrank k (U n) : ℚ) - (finrank k (F (n+1)) : ℚ))

def seq {B : Type} (x : Fin 8 → B) (n i : ℕ) := x (idx 6 (n+6*i))

def tail {B : Type} (z : ℕ → B) (i : ℕ) := z (i+1)

def bracket (x y : B) := x*y - y*x

def Z (a b : B) := bracket b (a^2)

def W (a b : B) := bracket b (Z a b)

def pair (F : Flag k B) (a b : B) : Flag k B :=
  ideal F 1 b ⊔ ideal F 2 (a^2)

/-- The larger space whose image under multiplication by b contains the
second delayed ideal and the two intersection representatives. -/
def triple (F : Flag k B) (a b c : B) : Flag k B :=
  pair F b c ⊔ ideal F 4 (W a b + Z a b*b) ⊔ ideal F 5 (a^2 * Z a b)

def family (F : Flag k B) (z : ℕ → B) : ℕ → Flag k B
  | 0 => F
  | 1 => ideal F 1 (z 0)
  | q+2 => right F (family F (tail z) (q+1) ⊔ ideal F 2 (z 0 ^ 2)) 1 (z 0)

def initialP (z : ℕ → B) : ℕ → B
  | 0 => 1
  | n+1 => z n * initialP z n

def initialQ (z : ℕ → B) (r : ℕ) := z (r-1) ^ 3 * initialP z (r-1)

end
end UnitDistance.Ihara.Three
