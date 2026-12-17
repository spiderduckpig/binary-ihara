module

public import UnitDistance.Ihara.Three.OperatorsCut
public import UnitDistance.Ihara.Three.OperatorsWeight
public import UnitDistance.Ihara.Three.Ladder

@[expose] public section

/-!
# Formal source of the lifted Taylor rows

An index pair records exponents of two, with the larger exponent first.
The row at (i,k) has weight 3·2ⁱ+2ᵏ and degree shift 4+i-k.
All coefficients used below have bounded support in the two indices.
-/
namespace UnitDistance.Ihara.Three.Operators
open UnitDistance.BinaryTower (ones)
open scoped Classical
set_option autoImplicit false
noncomputable section

abbrev Source (B : Type) := ℕ × ℕ → B

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
variable (x : ℕ → B) (E : ℕ → ℕ → Source B)

def unitRow (B : Type) [Ring B] (i k : ℕ) : Source B :=
  Pi.single (i,k) 1

def baseWt (i k : ℕ) : ℕ := 3*2^i+2^k

def edge (i k : ℕ) : ℕ := 3*(2^i+2^k)

/-- The diagonal uses idempotence, the other entries use commutation. -/
def curv (i k : ℕ) : ℕ → Source B :=
  if i = k then T x (2^i) (E i) + E i
  else T x (2^k) (E i) + T x (2^i) (E k)

/-- Relations of the recursive row lift, with no condition on the
valuation of the coefficients. -/
structure Lift : Prop where
  zero : ∀ i v, v ≤ 3*2^i → E i v = 0
  base : ∀ i k, k ≤ i → E i (baseWt i k) = unitRow B i k
  odd : ∀ i m, 3 < m → m%2 = 1 → E i (m * 2^i) = 0
  even : ∀ i m, 4 < m → m%2 = 0 → curv x E i i (m * 2^i) = 0
  low : ∀ i k m, k < i → m%2 = 1 → edge i k ≤ m * 2^k →
    curv x E i k (m * 2^k) = 0

/-- Weak order d+4, with the shift four canceled. -/
def Order (F : Flag K B) (d : ℕ) (v : Source B) : Prop :=
  ∀ j l, v (j,l) ∈ F (d-(j-l))

/-- All rows of the same degree except the distinguished row and
smaller types have strictly greater order. -/
def Leads (F : Flag K B) (i k n : ℕ) (z : B) (v : Source B) : Prop :=
  Order F (i-k+n) v ∧
  (∀ j l, (j,l) ≠ (i,k) → i-k ≤ j-l → v (j,l) ∈ F (i-k+n+1-(j-l))) ∧
  v (i,k) - z ∈ F (n+1)

end
end UnitDistance.Ihara.Three.Operators
