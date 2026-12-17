module

public import UnitDistance.BinaryTower.Weights
public import UnitDistance.BinaryTower.Masks

@[expose] public section

/-!
# Pricing selected leading vectors

A row records the index of the equation, the depth of cancellation,
its original degree and the list of required factors. The score uses the
whole upward closure in the multiplier variables. The formal certificates
in this file only price lists. Their realization by Fox rows is separate.
-/

namespace UnitDistance.BinaryTower
open Masks
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

abbrev Row := ℕ × ℕ × ℕ × Family
structure Plan where
  t : ℚ
  boundary : ℕ
  /-- First quartic direction. The cubic tables use only indices below 96. -/
  quarticStart : ℕ
  pos : 0 < t
  lt : t < 1

def standard : Plan := ⟨test,29,96,test_pos,test_lt⟩
def sixPlan (b : ℕ) : Plan := ⟨163/1000,b,96,by decide +kernel,by decide +kernel⟩

namespace Plan
variable (P : Plan)

def degree (i : ℕ) : ℕ := if i < 7 then 1 else if i < P.boundary then 2 else if i < P.quarticStart then 3 else 4
def wt (i : ℕ) : ℚ := P.t ^ P.degree i

def charge (x : Row) : ℚ :=
  (1-P.t) * P.t^(x.2.2.1+x.2.1-1) * rate P.wt 34 x.2.2.2

def saving : List Row → ℚ
  | [] => 0
  | x::xs => P.charge x + saving xs

/-- All unlisted equations are charged at full nominal cost. -/
def price (C : Cut) (L : List Row) : ℚ :=
  max (7 * P.t - 1) (6 * (P.t^2 + C.total P.t) - P.saving L)

theorem weight_nonneg (i : ℕ) : 0 ≤ P.wt i := pow_nonneg P.pos.le _

theorem charge_sound (x : Row) (s : Finset ℕ) (h : Fits x.2.2.2 s) :
    P.charge x * (∏ j ∈ s, (1+P.wt j)) ≤
      (1-P.t)*P.t^(x.2.2.1+x.2.1-1) * mass P.wt s x.2.2.2 := by
  unfold charge
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (rate_sound P.wt P.weight_nonneg 34 _ s h)
    (mul_nonneg (sub_nonneg.mpr P.lt.le) (pow_nonneg P.pos.le _))

end Plan
abbrev degree := standard.degree
abbrev saving := standard.saving
abbrev price := standard.price

def original (C : Cut) : List ℕ := 2 :: C.early.map fun p => ones p.2

def shape (available : List ℕ) (bound : ℕ) (x : Row) : Bool :=
  let (i,r,d,M) := x
  decide (available[i/6]? = some d ∧ 0 < r ∧ d+r ≤ 8) &&
    M.all fun m =>
      (m.all fun j => decide (j < bound)) && decide m.Nodup &&
        decide ((m.map degree).sum + d + r ≤ 8)

def sorted : ℕ → List Row → Bool
  | _, [] => true
  | prev, (i,r,_,_)::xs => decide (prev < i*9+r) && sorted (i*9+r) xs

def tableShape (C : Cut) (bound count : ℕ) (L : List Row) : Bool :=
  sorted 0 L && L.all (shape (original C) bound) &&
    decide ((L.map fun x => x.2.2.2.length).sum = count)

theorem shape_fits (l : List ℕ) (n : ℕ) (x : Row) (h : shape l n x = true) :
    Fits x.2.2.2 (Finset.range n) := by
  rcases x with ⟨i,r,d,M⟩
  simp only [shape, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro m hm j hj
  exact Finset.mem_range.mpr ((h.2 m hm).1.1 j hj)

end UnitDistance.BinaryTower
