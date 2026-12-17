module

public import Ihara.Tuples
public import Mathlib.GroupTheory.Index

@[expose] public section

/-!
# Inertia orbits on a finite set

Let P act via f and let α be a quotient of P with kernel U. We count
the U-orbits. For a two-sheeted equivariant map the fibre on orbits
has size one or two according as inertia exchanges the two sheets or
leaves them separate.
-/

namespace Ihara.Inertia
noncomputable section
set_option autoImplicit false

variable {P G Q : Type} [Group P] [Group G] [Group Q]
    (f : P →* G) (α : P →* Q) (X : Type) [MulAction G X]

def rel : Setoid X where
  r x y := ∃ u ∈ α.ker, f u • x = y
  iseqv := by
    constructor
    · intro x
      exact ⟨1,α.ker.one_mem,by rw [map_one,one_smul]⟩
    · rintro x _ ⟨u,hu,rfl⟩
      exact ⟨u⁻¹,α.ker.inv_mem hu,by rw [map_inv,inv_smul_smul]⟩
    · rintro x _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
      exact ⟨v*u,α.ker.mul_mem hv hu,by rw [map_mul,mul_smul]⟩

abbrev Orbit := Quotient (rel f α X)

def count := Nat.card (Orbit f α X)

def orbit (x : X) : Orbit f α X := Quotient.mk _ x

theorem orbit_out (t : Orbit f α X) : orbit f α X t.out = t := Quotient.out_eq _

theorem orbit_eq (x y : X) :
    orbit f α X x = orbit f α X y ↔ ∃ u ∈ α.ker, f u • x = y :=
  ⟨Quotient.exact,@Quotient.sound X (rel f α X) x y⟩

theorem count_le [Finite X] : count f α X ≤ Nat.card X :=
  Nat.card_le_card_of_surjective (orbit f α X) (fun t => ⟨t.out,orbit_out _ _ _ t⟩)

theorem card_le [Finite P] [Finite X] : Nat.card X ≤ Nat.card α.ker * count f α X := by
  rw [count,← Nat.card_prod]
  apply Nat.card_le_card_of_surjective (fun t : α.ker × Orbit f α X => f t.1.val • t.2.out)
  intro x
  obtain ⟨u,hu,he⟩ := (orbit_eq f α X _ x).mp (orbit_out f α X (orbit f α X x))
  exact ⟨(⟨u,hu⟩,orbit f α X x),he⟩

theorem trivial_count [Finite P] [Finite X] (h : α.ker = ⊥) :
    count f α X = Nat.card X := by
  refine le_antisymm (count_le _ _ _) ?_
  simpa [h] using card_le f α X

theorem translate (p : P) {x y : X} (h : orbit f α X x = orbit f α X y) :
    orbit f α X (f p • x) = orbit f α X (f p • y) := by
  obtain ⟨u,hu,rfl⟩ := (orbit_eq f α X x y).mp h
  exact (orbit_eq _ _ _ _ _).mpr ⟨p*u*p⁻¹,
    MonoidHom.mem_ker.mpr (by rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp hu,
      mul_one,mul_inv_cancel]),by rw [map_mul,map_mul,map_inv,mul_smul,inv_smul_smul,mul_smul]⟩

theorem translate_iff (p : P) (x y : X) :
    orbit f α X (f p • x) = orbit f α X (f p • y) ↔ orbit f α X x = orbit f α X y := by
  refine ⟨fun h => ?_,translate f α X p⟩
  simpa only [map_inv,inv_smul_smul] using translate f α X p⁻¹ h

variable {X} {Y : Type} [MulAction G Y] (π : Y → X)
    (comm : ∀ (g : G) (y : Y), π (g • y) = g • π y)

def project (comm : ∀ (g : G) (y : Y), π (g • y) = g • π y) :
    Orbit f α Y → Orbit f α X :=
  Quotient.map' π (by
    rintro y _ ⟨u,hu,rfl⟩
    exact ⟨u,hu,(comm _ _).symm⟩)

include comm

theorem project_orbit (y : Y) :
    project f α π comm (orbit f α Y y) = orbit f α X (π y) := rfl

theorem fibre_pair (x : X) (a b : Y) (ha : π a = x) (hb : π b = x)
    (hp : ∀ y, π y = x → y = a ∨ y = b)
    (R : Prop) [Decidable R] (hr : R ↔ orbit f α Y a = orbit f α Y b) :
    Nat.card {t // project f α π comm t = orbit f α X x} + (if R then 1 else 0) = 2 := by
  let Z := {t // project f α π comm t = orbit f α X x}
  let A : Z := ⟨orbit f α Y a,congrArg (orbit f α X) ha⟩
  let B : Z := ⟨orbit f α Y b,congrArg (orbit f α X) hb⟩
  have h : ∀ t : Z, t = A ∨ t = B := by
    rintro ⟨t,ht⟩
    obtain ⟨y,rfl⟩ := Quotient.exists_rep t
    obtain ⟨u,hu,he⟩ := (orbit_eq f α X (π y) x).mp ht
    have hy := hp (f u • y) ((comm _ _).trans he)
    exact hy.imp (fun h => Subtype.ext ((orbit_eq f α Y y a).mpr ⟨u,hu,h⟩))
      (fun h => Subtype.ext ((orbit_eq f α Y y b).mpr ⟨u,hu,h⟩))
  by_cases hR : R
  · rw [if_pos hR]
    have hab : A = B := Subtype.ext (hr.mp hR)
    have hz : Nat.card Z = 1 := Nat.card_eq_one_iff_exists.mpr
      ⟨B,fun t => (h t).elim (fun ht => ht.trans hab) id⟩
    exact congrArg (· + 1) hz
  · rw [if_neg hR,Nat.add_zero,Nat.card_eq_two_iff' A]
    exact ⟨B,fun he => hR (hr.mpr (congrArg Subtype.val he.symm)),
      fun t ht => (h t).resolve_left ht⟩

end
end Ihara.Inertia
