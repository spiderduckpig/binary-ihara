module

public import UnitDistance.Ihara.TriangularLift
public import UnitDistance.Ihara.Seed
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# A power series solution above the cubic

Write x = α + Y₀ for α³+α+1 = 0. There are five unknown coordinates
Y₀, w, u, v, r, and the last generator s is prescribed. The diagonal
coefficient in row zero is (x²+αx+α²+1)B(x). The other four are the
previously checked units in the integral equations.
-/

namespace UnitDistance.Ihara
open Code Adic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {R : Type} [CommRing R] {I : Ideal R} {n : ℕ}

theorem Adic.Near.code {x y : R} (h : Near I n x y) (c : ℕ) :
    Near I n (eval x c) (eval y c) := by
  induction c using Nat.binaryRec with
  | zero => exact Near.refl _
  | bit i a ih =>
    rw [eval_bit,eval_bit]
    exact (Near.refl _).add (h.mul ih)

theorem Adic.Near.pairing {C : Type} {e f : C → R} {x y : R}
    (h : Near I n x y) (he : ∀ c, Near I n (e c) (f c)) (c : C × C) :
    Near I n (pair e x c) (pair f y c) := (he _).add ((he _).mul h)

namespace Seed.CubicLift
abbrev V (R : Type) := Fin 5 → R

def H (a x : R) : R := x^2 + a*x + a^2 + 1

theorem factor {a : R} (ha : D a = 0) (b : R) :
    D (a+b) = H a (a+b)*b := by
  unfold H D
  unfold D at ha
  linear_combination ha

def center (a : R) (y : V R) := a + y 0
def f₀ (a : R) (y : V R) := eval (center a y)
def f₁ (a : R) (y : V R) := pair (f₀ a y) (y 1)
def f₂ (a : R) (y : V R) := pair (f₁ a y) (y 2)
def f₃ (a : R) (y : V R) := pair (f₂ a y) (y 3)

def offset (a : R) : Fin 5 → V R → R
  | 0 => fun _ => 0
  | 1 => fun y => f₀ a y c1.1
  | 2 => fun y => f₁ a y c2.1
  | 3 => fun y => f₂ a y c3.1
  | 4 => fun y => f₃ a y c4.1

def diag (a : R) : Fin 5 → V R → R
  | 0 => fun y => H a (center a y) * B (center a y)
  | 1 => fun y => f₀ a y c1.2
  | 2 => fun y => f₁ a y c2.2
  | 3 => fun y => f₂ a y c3.2
  | 4 => fun y => f₃ a y c4.2

def mult (a : R) : Fin 5 → V R → R
  | 0 | 1 | 2 => fun y => D (center a y)
  | 3 => fun y => y 1
  | 4 => fun y => y 2

def next (s : R) : Fin 5 → V R → R
  | 0 => fun y => y 1
  | 1 => fun y => y 2
  | 2 => fun y => y 3
  | 3 => fun y => y 4
  | 4 => fun _ => s

variable (a : R)

theorem near_offset (i : Fin 5) (n : ℕ) (x y : V R)
    (h : ∀ j, j < i → Near I n (x j) (y j)) :
    Near I n (offset a i x) (offset a i y) := by
  fin_cases i
  · exact Near.refl _
  · exact ((Near.refl a).add (h 0 (by decide))).code c1.1
  · exact (h 1 (by decide)).pairing (((Near.refl a).add (h 0 (by decide))).code) c2.1
  · exact (h 2 (by decide)).pairing
      ((h 1 (by decide)).pairing (((Near.refl a).add (h 0 (by decide))).code)) c3.1
  · exact (h 3 (by decide)).pairing ((h 2 (by decide)).pairing
      ((h 1 (by decide)).pairing (((Near.refl a).add (h 0 (by decide))).code))) c4.1

theorem near_diag (i : Fin 5) (n : ℕ) (x y : V R)
    (h : Adjacent I n x y) : Near I n (diag a i x) (diag a i y) := by
  have hx : Near I n (center a x) (center a y) := (Near.refl a).add (h 0)
  have hw : ∀ c, Near I n (f₁ a x c) (f₁ a y c) := (h 1).pairing hx.code
  have hu : ∀ c, Near I n (f₂ a x c) (f₂ a y c) := (h 2).pairing hw
  have hv : ∀ c, Near I n (f₃ a x c) (f₃ a y c) := (h 3).pairing hu
  fin_cases i
  · exact ((((hx.pow 2).add ((Near.refl a).mul hx)).add (Near.refl _)).add (Near.refl _)).mul
      ((hx.pow 2).add hx)
  · exact hx.code c1.2
  · exact hw c2.2
  · exact hu c3.2
  · exact hv c4.2

theorem near_mult (i : Fin 5) (n : ℕ) (x y : V R) (h : Adjacent I n x y) :
    Near I n (mult a i x) (mult a i y) := by
  have hx : Near I n (center a x) (center a y) := (Near.refl a).add (h 0)
  have hd : Near I n (D (center a x)) (D (center a y)) :=
    ((hx.pow 3).add hx).add (Near.refl _)
  fin_cases i
  · exact hd
  · exact hd
  · exact hd
  · exact h 1
  · exact h 2

theorem near_next (s : R) (i : Fin 5) (n : ℕ) (x y : V R) (h : Adjacent I n x y) :
    Near I n (next s i x) (next s i y) := by
  fin_cases i
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact Near.refl _

variable [CharP R 2] {a : R} (ha : D a = 0)
include ha

theorem div_zero {c : ℕ} (h : divisible c) : eval a c = 0 := by
  obtain ⟨q,rfl⟩ := h
  rw [eval_carry,evalD,ha,zero_mul]

theorem is_unit {c : ℕ} (h : unitMod c) : IsUnit (eval a c) := by
  obtain ⟨b,q,hq⟩ := h
  have hh := congrArg (eval a) hq
  rw [eval_add,eval_carry,eval_carry,evalD,ha,zero_mul,add_zero,eval_one] at hh
  exact isUnit_iff_exists_inv.mpr ⟨eval a b,hh⟩

theorem H_unit : IsUnit (H a a) := by
  have he : a^3+a = 1 := by
    apply add_right_cancel (b:= (1:R))
    rw [twice]
    exact ha
  refine isUnit_iff_exists_inv.mpr ⟨a,?_⟩
  rw [H,← pow_two,twice,zero_add]
  linear_combination he

theorem initA (i : Fin 5) : offset a i 0 = 0 := by
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk,offset,f₃,f₂,f₁,f₀,pair,center,
    Pi.zero_apply,mul_zero,add_zero]
  · exact div_zero ha div1
  · exact div_zero ha div2
  · exact div_zero ha div3
  · exact div_zero ha div4

theorem initB (i : Fin 5) : IsUnit (diag a i 0) := by
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk,diag,f₃,f₂,f₁,f₀,pair,center,
    Pi.zero_apply,mul_zero,add_zero]
  · rw [← evalB]
    exact (H_unit ha).mul (is_unit ha unit0)
  · exact is_unit ha unit1
  · exact is_unit ha unit2
  · exact is_unit ha unit3
  · exact is_unit ha unit4

def system {s : R} (hs : s ∈ I) : Adic.System 5 I where
  A := offset a
  B := diag a
  L := mult a
  Z := next s
  cA := near_offset a
  cB := near_diag a
  cL := near_mult a
  cZ := near_next s
  initA := initA ha
  initB := initB ha
  initL := by intro i; fin_cases i <;> simp [mult,center,ha]
  initZ := by intro i; fin_cases i <;> simp [next,hs]

end Seed.CubicLift
end
end UnitDistance.Ihara
