module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Certificates in a tower of binary quadratic algebras

Natural numbers encode univariate polynomials, from constant bit upwards.
Each quadratic step uses a pair of previous codes. The only equality test
on codes is ordinary equality of natural numbers and finite products.
-/
namespace UnitDistance.Ihara.Code
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {R : Type} [CommRing R]

def eval (x : R) : ℕ → R :=
  Nat.binaryRec (motive:=fun _ => R) 0 (fun b _ y => (if b then 1 else 0) + x*y)

@[simp] theorem eval_zero (x : R) : eval x 0 = 0 := rfl

theorem eval_bit (x : R) (b : Bool) (n : ℕ) :
    eval x (Nat.bit b n) = (if b then 1 else 0) + x * eval x n := by
  unfold eval
  apply Nat.binaryRec_eq
  left
  simp

@[simp] theorem eval_one (x : R) : eval x 1 = 1 := by
  simpa using eval_bit x true 0

theorem eval_even (x : R) (n : ℕ) : eval x (2*n) = x * eval x n := by
  simpa [Nat.bit] using eval_bit x false n

def carryAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel+1, a, b =>
    if a = 0 then 0 else
    (if a%2 = 1 then b else 0) ^^^ (2 * carryAux fuel (a/2) b)

def carry (a b : ℕ) := carryAux a a b

variable [CharP R 2]

theorem twice (x : R) : x + x = 0 := by
  rw [← two_mul, show (2:R) = 0 by simpa using CharP.cast_eq_zero R 2, zero_mul]

theorem eval_add (x : R) (a b : ℕ) : eval x (a ^^^ b) = eval x a + eval x b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit i a ih =>
    cases b using Nat.bitCasesOn with
    | bit j b =>
      rw [Nat.xor_bit, eval_bit, eval_bit, eval_bit, ih, mul_add]
      have h : (if (i != j) then (1:R) else 0) =
          (if i then 1 else 0) + (if j then 1 else 0) := by
        cases i <;> cases j <;> simp [twice]
      rw [h]
      abel

theorem eval_carryAux (x : R) (n a b : ℕ) (ha : a ≤ n) :
    eval x (carryAux n a b) = eval x a * eval x b := by
  induction n generalizing a with
  | zero =>
    have h : a = 0 := by omega
    simp [carryAux,h]
  | succ n ih =>
    rw [carryAux]
    split
    next h => simp [h]
    next h =>
      rw [eval_add,eval_even,ih _ (by omega)]
      cases a using Nat.bitCasesOn with
      | bit i a =>
        rw [Nat.bit_mod_two,Nat.bit_div_two,eval_bit]
        cases i <;> simp <;> ring

theorem eval_carry (x : R) (a b : ℕ) : eval x (carry a b) = eval x a * eval x b :=
  eval_carryAux x _ _ _ le_rfl

structure Ops (C : Type) where
  add : C → C → C
  mul : C → C → C

variable {C : Type}

def base : Ops ℕ := ⟨(· ^^^ ·), carry⟩

def quad (o : Ops C) (l c : C) : Ops (C × C) where
  add a b := (o.add a.1 b.1,o.add a.2 b.2)
  mul a b :=
    let t := o.mul a.2 b.2
    (o.add (o.mul a.1 b.1) (o.mul t c),
     o.add (o.add (o.mul a.1 b.2) (o.mul a.2 b.1)) (o.mul t l))

def pair (e : C → R) (z : R) (a : C × C) : R := e a.1 + e a.2 * z

structure Sound (o : Ops C) (e : C → R) : Prop where
  add : ∀ a b, e (o.add a b) = e a + e b
  mul : ∀ a b, e (o.mul a b) = e a * e b

theorem base_sound (x : R) : Sound base (eval x) := ⟨eval_add x,eval_carry x⟩

theorem Sound.quad {o : Ops C} {e : C → R} (h : Sound o e) (l c : C)
    {z : R} (hz : z^2 = e c + e l * z) : Sound (Code.quad o l c) (pair e z) := by
  constructor
  · intro a b
    simp only [Code.quad,pair,h.add]
    ring
  · intro a b
    simp only [Code.quad,pair,h.add,h.mul]
    linear_combination -(e a.2 * e b.2) * hz

/-- Check the identity after clearing the common denominator D² in the
translation. The original equation is D³(z² + z) = F. -/
def check (o : Ops C) (d l f n c : C) : Prop :=
  let dd := o.mul d d
  o.mul (o.mul dd dd) c =
    o.add (o.add (o.mul (o.mul d (o.mul l l)) f) (o.mul n n)) (o.mul (o.mul dd l) n)

instance {o : Ops C} {d l f n c : C} [DecidableEq C] : Decidable (check o d l f n c) := by
  unfold check
  infer_instance

section Field
variable {K : Type} [Field K] [CharP K 2]

theorem change_of_variable {o : Ops C} {e : C → K} (he : Sound o e)
    {d l f n c : C} (hc : check o d l f n c) {z y : K} (hd : e d ≠ 0)
    (hz : (e d)^3 * (z^2+z) = e f)
    (hy : (e d)^2 * y = (e d)^2 * e l * z + e n) :
    y^2 = e c + e l * y := by
  unfold check at hc
  have h := congrArg e hc
  simp only [he.add,he.mul] at h
  have h1 : (e d)^4 * (y^2 + e l * y) = (e d)^4 * e c := by
    calc
      _ = ((e d)^2 * y)^2 + (e d)^2 * e l * ((e d)^2 * y) := by ring
      _ = e d * (e l)^2 * ((e d)^3 * (z^2+z)) + (e n)^2 +
          (e d)^2 * e l * e n := by
        rw [hy,add_pow_char (p:=2)]
        ring
      _ = _ := by
        rw [hz]
        convert h.symm using 1 <;> ring
  have h2 := mul_left_cancel₀ (pow_ne_zero 4 hd) h1
  rw [← h2,add_assoc,twice,add_zero]

end Field
end UnitDistance.Ihara.Code

namespace UnitDistance.Ihara.Code

/-- A binary polynomial divisible by X³ + X + 1. -/
def divisible (a : ℕ) : Prop := ∃ q, carry 11 q = a

/-- Explicit Bézout witness for a unit modulo X³ + X + 1. -/
def unitMod (a : ℕ) : Prop := ∃ b q, carry a b ^^^ carry 11 q = 1

end UnitDistance.Ihara.Code
