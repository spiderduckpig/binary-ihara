module

public import UnitDistance.Ihara.RootProduct
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Correcting a primitive on the residue-field quotient

A provisional primitive has the right differences on the translations.
The remaining differences are constants. They descend to the residue-field
group and one trace-one constant corrects all of them at the same time.
In particular the lift of Frobenius need not fix the translation generator.
-/
namespace UnitDistance.Ihara.Local
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {H B E : Type} [Group H] [Group B] [Fintype B] [Field E]

/-- The action on the local field and on its constant subfield. -/
structure Trace (E : Type) [Field E] (q : H →* B) where
  act : H → E ≃+* E
  comp : ∀ g h x, act (g*h) x = act g (act h x)
  constants : Subfield E
  stable : ∀ g x, x ∈ constants → act g x ∈ constants
  trivial : ∀ g, q g = 1 → ∀ x ∈ constants, act g x = x
  rep : B → H
  section_eq : ∀ i, q (rep i) = i
  b : E
  mem : b ∈ constants
  trace_one : ∑ i : B, act (rep i) b = 1

namespace Trace
variable {q : H →* B} (T : Trace E q)

def weight (i : B) : E := T.act (T.rep i) T.b

theorem weight_sum : ∑ i : B, T.weight i = 1 := T.trace_one

theorem weight_mem (i : B) : T.weight i ∈ T.constants := T.stable _ _ T.mem

theorem same_on_constants {g h : H} (he : q g = q h) (x : E) (hx : x ∈ T.constants) :
    T.act g x = T.act h x := by
  have hk : q (h⁻¹*g) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
  calc
    _ = T.act (h*(h⁻¹*g)) x := by rw [mul_inv_cancel_left]
    _ = _ := by rw [T.comp,T.trivial _ hk _ hx]

theorem weight_action (g : H) (i : B) : T.act g (T.weight i) = T.weight (q g*i) := by
  unfold weight
  rw [← T.comp]
  exact T.same_on_constants (by rw [map_mul,T.section_eq,T.section_eq]) _ T.mem

theorem cocycle_eq (f : H → E) (hf : ∀ g h, f (g*h) = f g + T.act g (f h))
    (hk : ∀ g, q g = 1 → f g = 0) {g h : H} (he : q g = q h) : f g = f h := by
  have hq : q (h⁻¹*g) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
  calc
    f g = f (h*(h⁻¹*g)) := by rw [mul_inv_cancel_left]
    _ = f h := by rw [hf,hk _ hq,map_zero,add_zero]

def correction (f : H → E) : E := -(∑ i : B, f (T.rep i) * T.weight i)

theorem correction_mem (f : H → E) (hc : ∀ g, f g ∈ T.constants) :
    T.correction f ∈ T.constants := by
  apply neg_mem
  exact sum_mem fun i _ => mul_mem (hc _) (T.weight_mem _)

theorem correction_action (f : H → E) (hf : ∀ g h, f (g*h) = f g + T.act g (f h))
    (hk : ∀ g, q g = 1 → f g = 0) (g : H) :
    T.act g (T.correction f) = T.correction f + f g := by
  have hi (i : B) : T.act g (f (T.rep i)) = f (T.rep (q g*i)) - f g := by
    have he : q (g*T.rep i) = q (T.rep (q g*i)) := by rw [map_mul,T.section_eq,T.section_eq]
    rw [← T.cocycle_eq f hf hk he,hf,add_sub_cancel_left]
  have hreindex (y : B → E) : ∑ i : B, y (q g*i) = ∑ i : B, y i :=
    Equiv.sum_comp (Equiv.mulLeft (q g)) y
  unfold correction
  rw [map_neg,map_sum]
  simp only [map_mul,hi,T.weight_action,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [hreindex (fun i => f (T.rep i) * T.weight i),hreindex T.weight,T.weight_sum,mul_one]
  abel

/-- It suffices to solve a scalar character on inertia and have constant
errors on the remaining elements. -/
theorem correct (χ : H → E) (hχ : ∀ g h, χ (g*h) = χ g + T.act g (χ h))
    (z : E) (hc : ∀ g, χ g - (T.act g z - z) ∈ T.constants)
    (hk : ∀ g, q g = 1 → T.act g z - z = χ g) :
    ∃ c ∈ T.constants, ∀ g, T.act g (z+c) = z+c+χ g := by
  let f := fun g => χ g - (T.act g z - z)
  have hf : ∀ g h, f (g*h) = f g + T.act g (f h) := by
    intro g h
    simp only [f,T.comp,hχ,map_sub]
    abel
  have hk0 : ∀ g, q g = 1 → f g = 0 := by
    intro g hg
    unfold f
    rw [hk g hg,sub_self]
  refine ⟨T.correction f,T.correction_mem _ hc,?_⟩
  intro g
  rw [map_add,T.correction_action f hf hk0]
  unfold f
  abel

theorem unramified (χ : H → E) (hχ : ∀ g h, χ (g*h) = χ g + T.act g (χ h))
    (hc : ∀ g, χ g ∈ T.constants) (hk : ∀ g, q g = 1 → χ g = 0) :
    ∃ y ∈ T.constants, ∀ g, T.act g y = y + χ g :=
  ⟨T.correction χ,T.correction_mem _ hc,T.correction_action χ hχ hk⟩

end Trace
end
end UnitDistance.Ihara.Local
