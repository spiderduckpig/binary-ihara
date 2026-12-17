module

public import UnitDistance.Ihara.Three.Curvature

@[expose] public section

/-!
# Parts of the Bianchi identity below the edge

At fixed indices i ≥ k ≥ a we keep the curvature terms of weight
strictly below their edge. Two total weights correspond to m=0 and m=1.
-/
namespace UnitDistance.Ihara.Three.Operators
open UnitDistance.BinaryTower (ones)
open MulOpposite PowerSeries
set_option autoImplicit false
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B]

def pin (i k a m : ℕ) := edge i k + 3*2^a - 2^(a+1-m)

def back (x : ℕ → B) (k l : ℕ) := x (k-l)

def target (x : ℕ → B) (k a m : ℕ) :=
  if m = 0 then x a ^ 2 * initialP (back x k) (k-a+1)
  else Z (x a) (x (a-1)) * initialP (back x k) (k-a+2)

variable (x : ℕ → B) (E : ℕ → ℕ → Source B)

def piece (i k a w : ℕ) : Source B :=
  T x (2^a) (fun v => if v < edge i k then curv x E i k v else 0) w

def cross (i k a w : ℕ) : Source B :=
  (if a < i then piece x E k a i w else 0) +
  (if a < k ∧ k < i then piece x E i a k w else 0)

def triad (i k a w : ℕ) : Source B := piece x E i k a w + cross x E i k a w

/-- The curvature coefficient through one binary interval. -/
def Window (F : Flag K B) (A : ℕ) : Prop :=
  ∀ {i k n : ℕ}, k ≤ i → A ≤ 2^k → 0 < n → n < 2*2^k →
    Leads F i k (ones n) (unop (coeff n (P x).inv))
      (curv x E i k (baseWt i k+n))

end
end UnitDistance.Ihara.Three.Operators
