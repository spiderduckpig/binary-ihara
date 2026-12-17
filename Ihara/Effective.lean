module

public import Ihara.Cofinal
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

/-!
# Effective action on the coefficient ring

Take the automorphism group modulo automorphisms fixing every element of
the coefficient ring. This quotient retains the continuous action and
makes the finite coordinate argument applicable.
-/

namespace Ihara.Resolution

noncomputable section
set_option autoImplicit false

variable {k Γ R : Type} [Field k] [Group Γ] [TopologicalSpace Γ] [CommRing R]
    (E : Resolution k Γ R)

def action : Γ →* RingAut R where
  toFun x :=
    { E.act x with
      invFun := E.act x⁻¹
      left_inv := fun a => by
        change E.act x⁻¹ (E.act x a) = a
        rw [← E.mul,inv_mul_cancel,E.identity]
      right_inv := fun a => by
        change E.act x (E.act x⁻¹ a) = a
        rw [← E.mul,mul_inv_cancel,E.identity] }
  map_one' := RingEquiv.ext (fun a => E.identity a)
  map_mul' x y := RingEquiv.ext (fun a => E.mul x y a)

abbrev Deck := Γ ⧸ E.action.ker

def quotient : Γ →* E.Deck := QuotientGroup.mk' _

theorem quotient_onto : Function.Surjective E.quotient := QuotientGroup.mk'_surjective _

theorem quotient_continuous : Continuous E.quotient := QuotientGroup.continuous_mk

def effective : Resolution k E.Deck R where
  scalar := E.scalar
  faithful := E.faithful
  act := fun g => (QuotientGroup.kerLift E.action g).toRingHom
  identity := by
    intro a
    rw [map_one]
    rfl
  mul := by
    intro x y a
    rw [map_mul]
    rfl
  fixed := by
    intro x a
    obtain ⟨g,rfl⟩ := E.quotient_onto x
    exact E.fixed g a
  smooth := by
    intro a s
    exact E.smooth a s
  D := E.D
  comm := by
    intro x a
    obtain ⟨g,rfl⟩ := E.quotient_onto x
    exact E.comm g a
  onto := E.onto
  exactness := E.exactness

theorem effective_apply (x : Γ) (a : R) : E.effective.act (E.quotient x) a = E.act x a := rfl

theorem effective_faithful : E.effective.Faithful := by
  intro x y h
  exact QuotientGroup.kerLift_injective E.action (RingEquiv.ext h)

theorem effective_fixed (a : R) :
    (∀ x, E.effective.act x a = a) ↔ ∀ x, E.act x a = a := by
  refine ⟨fun h g => h (E.quotient g),?_⟩
  intro h x
  obtain ⟨g,rfl⟩ := E.quotient_onto x
  exact h g

theorem effective_generated (hg : E.Generated) : E.effective.Generated :=
  fun S hs => hg S (fun a h => hs a ((E.effective_fixed a).mpr h))

theorem effective_traces [CompactSpace Γ] [Fintype k] (hg : E.Generated)
    {O : Type} [CommRing O] (j : O →+* R)
    (hj : ∀ x a, E.act x (j a) = j a)
    (full : ∀ z, (∀ x, E.act x z = z) → ∃ a, j a = z)
    (hinj : Function.Injective j) (hint : j.IsIntegral) :
    E.effective.FiniteTraces :=
  E.effective.finiteTraces j (fun x a => (E.effective_fixed _).mpr (fun g => hj g a) x)
    (fun z h => full z ((E.effective_fixed z).mp h)) hinj hint (E.effective_generated hg)
    E.effective_faithful

end
end Ihara.Resolution
