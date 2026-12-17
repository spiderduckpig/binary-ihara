module

public import Ihara.OrbitIndex

@[expose] public section

/-!
# The change in the sum of residue degrees

When both lifts at a representative of a branch j have the same
inertia orbit, that branch costs its full residue multiplicity dⱼ.
Every other branch doubles its contribution.
-/

namespace Ihara.Inertia
noncomputable section
set_option autoImplicit false
open Tuples

theorem sum_fibres {S T : Type} [Finite S] [Fintype T] (g : S → T) :
    ∑ t, Nat.card {s // g s = t} = Nat.card S := by
  classical
  let _ := Fintype.ofFinite S
  simpa only [Nat.card_eq_fintype_card,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    mul_one] using Fintype.sum_fiberwise g (fun _ => 1 : S → ℕ)

variable {P G Q : Type} [Group P] [Group G] [Group Q]
    (f : P →* G) (α : P →* Q) (X : Type) [MulAction G X]
    {F Ψ : Type} [Field F] [Field Ψ] [Algebra F Ψ]
    (e : Gal(Ψ/F) →* P) (he : Function.Surjective e) (hα : Function.Surjective α)
    [Finite X] [Fintype (Branch (f.comp e) X)]

include he hα

theorem sum_index :
    ∑ j, (image f α X (point (f.comp e) X j)).index = count f α X := by
  simp_rw [← fibre_index f α X e he hα]
  exact sum_fibres (classify f α X e he)

variable {X} {Y : Type} [MulAction G Y] (π : Y → X)
    (comm : ∀ (g : G) (y : Y), π (g • y) = g • π y)
    (R : Branch (f.comp e) X → Prop) [DecidablePred R]

/-- The two lifts are specified only at the chosen branch representatives. -/
def Pairs : Prop :=
  ∀ j, ∃ a b, π a = point (f.comp e) X j ∧ π b = point (f.comp e) X j ∧
    (∀ y, π y = point (f.comp e) X j → y = a ∨ y = b) ∧
    (R j ↔ orbit f α Y a = orbit f α Y b)

include comm
omit hα in
theorem fibre_cost (pairs : Pairs f α e π R) (t : Orbit f α X) :
    Nat.card {s // project f α π comm s = t} +
      (if R (classify f α X e he t) then 1 else 0) = 2 := by
  let j := classify f α X e he t
  let x := point (f.comp e) X j
  obtain ⟨u,hu⟩ := representative f α X e he t j rfl
  obtain ⟨a,b,ha,hb,hp,hr⟩ := pairs j
  have hp' : ∀ y, π y = f u • x → y = f u • a ∨ y = f u • b := by
    intro y hy
    have h : π ((f u)⁻¹ • y) = x := by rw [comm,hy,inv_smul_smul]
    exact (hp _ h).imp (fun h => inv_smul_eq_iff.mp h) (fun h => inv_smul_eq_iff.mp h)
  have h := fibre_pair f α π comm (f u • x) (f u • a) (f u • b)
    ((comm _ _).trans (congrArg (fun s => f u • s) ha))
    ((comm _ _).trans (congrArg (fun s => f u • s) hb)) hp' (R j)
    (hr.trans (translate_iff f α Y u a b).symm)
  change orbit f α X (f u • x) = t at hu
  rw [hu] at h
  exact h

theorem double_count [Finite Y] (pairs : Pairs f α e π R) :
    count f α Y + (∑ j, if R j then (image f α X (point (f.comp e) X j)).index else 0)
      = 2 * count f α X := by
  classical
  let _ := Fintype.ofFinite (Orbit f α X)
  let c := classify f α X e he
  have hc : ∑ t, (if R (c t) then 1 else 0 : ℕ) =
      ∑ j, if R j then (image f α X (point (f.comp e) X j)).index else 0 := by
    rw [← Fintype.sum_fiberwise' c (fun j => if R j then 1 else (0 : ℕ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
      show Nat.card {s // c s = j} = _ from fibre_index f α X e he hα j]
    split <;> simp
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun t _ => fibre_cost f α e he π comm R pairs t)
  rw [Finset.sum_add_distrib,sum_fibres,hc,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,← Nat.card_eq_fintype_card,mul_comm] at h
  exact h

end
end Ihara.Inertia
