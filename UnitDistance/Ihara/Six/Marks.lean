module

public import UnitDistance.Ihara.Six.Start
public import UnitDistance.Ihara.Six.Quintic

@[expose] public section

/-!
# Coordinates of the marked places on the rational line

Use the two rational values of x, the distinguished quintic, and a
chosen ordinary fiber in each requested degree. The first extension
splits above every one of these places.
-/
namespace UnitDistance.Ihara.Six
open Seed Series Curve LaurentSeries Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096

def digit (b : Bool) : k := if b then 1 else 0

abbrev bitPoint (b : Bool) : Point where
  R := k
  a := digit b
  all z := (Seed.rational (digit b)).algebraMap_mem z
  d := 1
  size := by rw [Nat.card_zmod,pow_one]

theorem bit_poly (b : Bool) : (bitPoint b).poly = X - C (digit b) := by
  have hd : aeval (digit b) (X - C (digit b)) = 0 := by simp
  exact (eq_of_monic_of_dvd_of_natDegree_le (bitPoint b).monic
    (monic_X_sub_C _) (minpoly.dvd k (digit b) hd)
    (by rw [(bitPoint b).degree,natDegree_X_sub_C])).symm

theorem bit_injective : Function.Injective (fun b => (bitPoint b).poly) := by
  intro b c h
  change (bitPoint b).poly = (bitPoint c).poly at h
  rw [bit_poly,bit_poly] at h
  have he := C_injective (sub_right_injective h)
  cases b <;> cases c <;> simp [digit] at *

def bitFiber (b : Bool) : Fiber 1 where
  p := bitPoint b
  degree := rfl
  y := 0
  z := 0
  unit := by
    change den (digit b) ≠ 0
    cases b <;> simp [den,digit,Code.twice]
  first := by
    change (0:k)^2+0 = ell (digit b)
    cases b <;> simp [ell,digit,Code.twice]
  second := by
    change (0:k)^2+0 = rhs (digit b) 0
    cases b <;> simp [rhs,top,digit,Code.twice]

theorem bit_other (b : Bool) : rhs (bitFiber b).p.a ((bitFiber b).y+1) = 0 := by
  change rhs (digit b) ((0:k)+1) = 0
  cases b <;> simp [rhs,top,slope,digit,Code.twice]

theorem Fiber.ne_pole {d : ℕ} (r : Fiber d) (q : Quintic) : r.p.poly ≠ q.p.poly := by
  intro h
  have he := r.p.root
  rw [h,q.polynomial,eval_den] at he
  exact r.unit he

structure Marks (S : Type) (f : S → ℕ) where
  q : Quintic
  branch : ∀ i, Fiber (f i)
  unique : Function.Injective f
  large : ∀ i, 1 < f i

abbrev Base (S : Type) := Option (Bool ⊕ S)

namespace Marks
variable {S : Type} {f : S → ℕ} (a : Marks S f)

abbrev degree (f : S → ℕ) : Bool ⊕ S → ℕ := Sum.elim (fun _ => 1) f

def regular : (i : Bool ⊕ S) → Fiber (degree f i)
  | .inl b => bitFiber b
  | .inr i => a.branch i

def atBase : Base S → Point
  | none => a.q.p
  | some i => (a.regular i).p

def first : (i : Base S) → (a.atBase i).R
  | none => a.q.p.a^4
  | some i => (a.regular i).y

theorem equation (i : Base S) : (a.first i)^2+a.first i = ell (a.atBase i).a := by
  cases i with
  | none => exact root _ a.q.zero
  | some i => exact (a.regular i).first

theorem distinct : Function.Injective (fun i => (a.atBase i).poly) := by
  rintro (_|i) (_|j) he
  · rfl
  · exact ((a.regular j).ne_pole a.q he.symm).elim
  · exact ((a.regular i).ne_pole a.q he).elim
  change (a.regular i).p.poly = (a.regular j).p.poly at he
  have h := congrArg natDegree he
  rw [(a.regular i).p.degree,(a.regular j).p.degree,
    (a.regular i).degree,(a.regular j).degree] at h
  cases i with
  | inl b =>
    cases j with
    | inl c => exact congrArg (fun z => some (Sum.inl z)) (bit_injective he)
    | inr j => exact (a.large j).ne h |>.elim
  | inr i =>
    cases j with
    | inl c => exact (a.large i).ne h.symm |>.elim
    | inr j => exact congrArg (fun z => some (Sum.inr z)) (a.unique h)

variable [Fintype S]

def support : Support (Base S) := ⟨a.atBase,a.distinct⟩

abbrev line := a.support.initial

theorem affine_first : ell indet ∈ affine a.support.t := by
  have hx := a.support.affine_indet
  exact (normalization _).add_mem ((normalization _).pow_mem hx 3) hx

theorem affine_den : (den indet)⁻¹ ∈ affine a.support.t := by
  have h : (aeval indet a.q.p.poly)⁻¹ ∈ normalization {a.support.t} :=
    a.support.affine_inv none
  rwa [a.q.polynomial,eval_den] at h

end Marks

end
end UnitDistance.Ihara.Six
