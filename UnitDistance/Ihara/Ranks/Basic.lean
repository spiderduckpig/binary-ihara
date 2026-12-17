module

public import Ihara.Weights
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Rank and filtration conventions for the last-letter rows. A column has
degree one. Its coefficient is read modulo filtration level n at cutoff n. -/

namespace UnitDistance.Ihara.Ranks
open Module Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {k B ι : Type*} [Field k] [Ring B] [Algebra k B]

structure Filtered (F : ℕ → Submodule k B) : Prop where
  anti : Antitone F
  whole : F 0 = ⊤
  mul : ∀ {i j : ℕ} {x y : B}, x ∈ F i → y ∈ F j → x * y ∈ F (i+j)

def W (F : ℕ → Submodule k B) (n : ℕ) : Submodule k (ι → B) :=
  Submodule.pi Set.univ (fun _ => F n)

theorem mem_W {F : ℕ → Submodule k B} {n : ℕ} {r : ι → B} :
    r ∈ W F n ↔ ∀ j, r j ∈ F n :=
  ⟨fun h j => h j trivial, fun h j _ => h j⟩

def multiply (k : Type*) [Field k] [Algebra k B] (r : ι → B) : B →ₗ[k] (ι → B) where
  toFun a j := a * r j
  map_add' a b := by funext j; exact add_mul a b (r j)
  map_smul' c a := by funext j; exact smul_mul_assoc c a (r j)

def row (k : Type*) [Field k] [Algebra k B] (r : ι → B) : Submodule k (ι → B) :=
  LinearMap.range (multiply k r)

theorem mem_row {r : ι → B} (a : B) : (fun j => a * r j) ∈ row k r :=
  ⟨a,rfl⟩

def size (F : ℕ → Submodule k B) (n : ℕ) : ℚ := finrank k (B ⧸ F n)

def hilbert (F : ℕ → Submodule k B) (t : ℚ) (m : ℕ) : ℚ :=
  _root_.Ihara.mass t m (size F) / t

def seen (F : ℕ → Submodule k B) (U : Submodule k (ι → B)) (n : ℕ) : ℚ :=
  finrank k (U.map (W F n).mkQ)

def cost (F : ℕ → Submodule k B) (U : Submodule k (ι → B)) (t : ℚ) (m : ℕ) : ℚ :=
  _root_.Ihara.mass t m (seen F U)

def price (t c : ℚ) := (1+t^2) / (1+t) * (t^2+c)

/-- x is the local letter, r the derivative of its perturbed square.
The vector v can be taken to be the row of the single letter. -/
structure Square (F : ℕ → Submodule k B) (x : B) (r : ι → B) : Prop where
  degree : x ∈ F 1
  square : x*x ∈ F 3
  shape : ∃ v : ι → B, ∀ j, r j - x*v j ∈ F 2

/-- The row s has nominal degree l. Multiplication by x cancels it
against a multiple of the square row r to one additional order. -/
structure Outer (F : ℕ → Submodule k B) (x : B) (r s : ι → B) (l : ℕ) : Prop where
  positive : 1 ≤ l
  degree : ∀ j, s j ∈ F (l-1)
  cancel : ∃ y : B, ∀ j, x*s j + y*r j ∈ F (l+1)

def block {J : Type*} (k : Type*) [Field k] [Algebra k B] (r : ι → B) (s : J → ι → B) :
    Submodule k (ι → B) := row k r ⊔ ⨆ j, row k (s j)

end
end UnitDistance.Ihara.Ranks

