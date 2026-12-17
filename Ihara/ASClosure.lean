module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

/-!
# The affine Artin–Schreier ring

Inside a separably closed field, take the least subalgebra over O containing
all solutions of z^p - z = a whenever it contains a. This algebra is integral
over O. The difference map on it is onto with kernel the prime field.
-/

namespace Ihara

open Polynomial
noncomputable section
set_option autoImplicit false

variable (p : ℕ) (O Ω : Type) [CommRing O] [Field Ω] [Algebra O Ω]

def asClosure : Subalgebra O Ω where
  carrier := {z | ∀ S : Subalgebra O Ω, (∀ x : Ω, x^p - x ∈ S → x ∈ S) → z ∈ S}
  zero_mem' S _ := S.zero_mem
  one_mem' S _ := S.one_mem
  add_mem' ha hb S h := S.add_mem (ha S h) (hb S h)
  mul_mem' ha hb S h := S.mul_mem (ha S h) (hb S h)
  algebraMap_mem' a S _ := S.algebraMap_mem a

namespace asClosure

theorem closed {z : Ω} (hz : z^p - z ∈ asClosure p O Ω) : z ∈ asClosure p O Ω :=
  fun S h => h z (hz S h)

theorem least (S : Subalgebra O Ω) (h : ∀ x : Ω, x^p - x ∈ S → x ∈ S) :
    asClosure p O Ω ≤ S := fun _ hz => hz S h

/-- The construction is functorial for maps between ambient fields
which take the affine coefficient ring into the new coefficient ring. -/
theorem map_mem {O' Ω' : Type} [CommRing O'] [Field Ω'] [Algebra O' Ω']
    (f : Ω →+* Ω') (hf : ∀ a : O, f (algebraMap O Ω a) ∈ asClosure p O' Ω')
    {z : Ω} (hz : z ∈ asClosure p O Ω) : f z ∈ asClosure p O' Ω' := by
  let S : Subalgebra O Ω :=
    { carrier := {x | f x ∈ asClosure p O' Ω'}
      one_mem' := by simp
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        change f (x+y) ∈ asClosure p O' Ω'
        rw [map_add]
        exact Subalgebra.add_mem _ hx hy
      mul_mem' := fun {x y} hx hy => by
        change f (x*y) ∈ asClosure p O' Ω'
        rw [map_mul]
        exact Subalgebra.mul_mem _ hx hy
      algebraMap_mem' := hf }
  refine least p O Ω S ?_ hz
  intro x hx
  apply closed p O' Ω'
  simpa only [map_sub,map_pow] using (show f (x^p-x) ∈ asClosure p O' Ω' from hx)

variable [Fact p.Prime]

theorem integral_member {z : Ω} (hz : z ∈ asClosure p O Ω) : IsIntegral O z := by
  refine least p O Ω (integralClosure O Ω) ?_ hz
  intro x hx
  let a : integralClosure O Ω := ⟨x^p-x,hx⟩
  have hi : IsIntegral (integralClosure O Ω) x := by
    refine ⟨X^p - (X + C a),monic_X_pow_sub ?_,?_⟩
    · rw [degree_X_add_C]
      exact_mod_cast (Fact.out : p.Prime).one_lt
    · simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_add,eval₂_C]
      change x^p - (x + (x^p - x)) = 0
      rw [add_comm x (x^p-x),sub_add_cancel,sub_self]
  exact isIntegral_trans (R := O) x hi

theorem integral_map : (algebraMap O (asClosure p O Ω)).IsIntegral := by
  intro a
  exact (isIntegral_algHom_iff (asClosure p O Ω).val Subtype.val_injective).mp
    (integral_member p O Ω a.property)

variable [CharP Ω p]

instance charP : CharP (asClosure p O Ω) p :=
  (asClosure p O Ω).val.toRingHom.charP Subtype.val_injective p

def scalar : ZMod p →+* asClosure p O Ω := ZMod.castHom (m := p) dvd_rfl _

def D : asClosure p O Ω →+ asClosure p O Ω :=
  (frobenius (asClosure p O Ω) p).toAddMonoidHom - AddMonoidHom.id _

theorem D_eq (z : asClosure p O Ω) : D p O Ω z = z^p - z := rfl

theorem exactness (z : asClosure p O Ω) :
    D p O Ω z = 0 ↔ ∃ c, scalar p O Ω c = z := by
  rw [D_eq,sub_eq_zero]
  constructor
  · intro he
    have h : z.val ^ p = z.val := congrArg Subtype.val he
    obtain ⟨m,hm⟩ := (mem_bot_iff_intCast p Ω).mp
      ((Subfield.mem_bot_iff_pow_eq_self Ω p).mpr h)
    refine ⟨(m : ZMod p),?_⟩
    rw [map_intCast]
    apply Subtype.ext
    exact (map_intCast (asClosure p O Ω).val m).trans hm
  · rintro ⟨c,rfl⟩
    rw [← map_pow,ZMod.pow_card]

theorem surjective [IsSepClosed Ω] : Function.Surjective (D p O Ω) := by
  intro a
  obtain ⟨z,hz⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C'
    p p (1 : Ω) (-1) (-a.val) dvd_rfl (Fact.out : p.Prime).two_le (neg_ne_zero.mpr one_ne_zero)
  have he : z^p - z = a.val := by
    rw [one_mul,neg_one_mul,← sub_eq_add_neg,← sub_eq_add_neg,sub_eq_zero] at hz
    exact hz
  have h : z ∈ asClosure p O Ω := closed p O Ω (by rw [he]; exact a.property)
  exact ⟨⟨z,h⟩,Subtype.ext he⟩

end asClosure
end
end Ihara
