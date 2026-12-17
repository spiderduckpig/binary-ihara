module

public import UnitDistance.Ihara.Eight.Data
public import UnitDistance.Ihara.Three.AdjoinData
public import UnitDistance.Ihara.Three.OperatorsDelta

@[expose] public section

/-!
# Taylor rows before identifying the residue classes

An absolute allowance in the numerator of the pole estimate permits
ordinary nonnegative integral weights. The span at a position includes
all earlier tops and the smaller weights at the current top.
-/
namespace UnitDistance.Ihara.Eight
open Three Three.Operators Ranks
open UnitDistance.BinaryTower.Presentation (X)
set_option autoImplicit false
noncomputable section

variable {K B ι : Type} [Field K] [Ring B] [Algebra K B]

def aboveCut (S i v : ℕ) : Prop := cut.a*2^i + S < cut.b*v

/-- D is indexed by the exponent of the top bit and the actual weight. -/
def earlier (K : Type) [Field K] [Algebra K B] (D : ℕ → ℕ → ι → B)
    (S i w : ℕ) : Submodule K (ι → B) :=
  ⨆ j, ⨆ v, ⨆ (_ : j < i ∨ j = i ∧ v < w), ⨆ (_ : aboveCut S j v), row K (D j v)

def past (K : Type) [Field K] [Algebra K B] (D : ℕ → ℕ → ι → B)
    (S i : ℕ) := earlier K D S i 0

def inc (F : Flag K B) (R : Submodule K (ι → B)) (b : ι → B) (t : ℚ) (L : ℕ) :=
  cost F (R ⊔ row K b) t L - cost F R t L

/-- A leading coefficient delaying the row modulo the span of its predecessors. -/
def Admits (F : Flag K B) (R : Submodule K (ι → B)) (b : ι → B)
    (d q n : ℕ) (z : B) : Prop :=
  z ∈ F n ∧ ∃ u : B, u-z ∈ F (n+1) ∧ u • b ∈ R ⊔ Ranks.W F (d+n+q-1)

structure Laws (F : Flag K B) (x : ℕ → B) (D : ℕ → ℕ → ι → B) (S : ℕ) : Prop where
  letter : ∀ i, x i ∈ F 1
  pole : ∀ i v u, aboveCut S i u → entry x (2^i) v u = 0
  weight : ∀ i v, D i v ∈ Ranks.W F (High.weight i v - 1)
  odd : ∀ i m, 1 < m → m%2 = 1 → D i (m*2^i) = 0
  idem : ∀ i, T x (2^i) (D i) = D i
  comm : ∀ i j, T x (2^i) (D j) = T x (2^j) (D i)

def wideD [Algebra (ZMod 2) B] (x : ℕ → B) (i v : ℕ) : ℕ → B :=
  Ranks.D x (q X (2^i) v)

end
end UnitDistance.Ihara.Eight
