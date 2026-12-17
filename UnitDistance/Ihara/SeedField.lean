module

public import UnitDistance.Ihara.Ladder

@[expose] public section

/-!
# Field of the original equations

The translated coordinates belong to the field of the original equations.
The last coordinate alone generates the extension by its degree.
-/
namespace UnitDistance.Ihara.Seed
open Code Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K : Type} [Field K] [Algebra k K] [CharP K 2] {x : K}

section Closure
variable {L : IntermediateField (rational x) K}

theorem eval_mem (L : IntermediateField (rational x) K) (n : ℕ) : eval x n ∈ L := by
  induction n using Nat.binaryRec with
  | zero => rw [eval_zero]; exact zero_mem _
  | bit b n ih =>
    rw [eval_bit]
    refine add_mem ?_ (mul_mem (contains_rational L (rational_x x)) ih)
    cases b
    · exact zero_mem _
    · exact one_mem _

theorem pair_mem {C : Type} {e : C → K} (h : ∀ c, e c ∈ L) {y : K}
    (hy : y ∈ L) (a : C × C) : pair e y a ∈ L :=
  add_mem (h _) (mul_mem (h _) hy)

theorem translate_mem {l z n : K} (hl : l ∈ L) (hz : z ∈ L) (hn : n ∈ L) :
    translate (D x) l z n ∈ L :=
  add_mem (mul_mem hl hz) (div_mem hn (pow_mem (contains_rational L (rational_D x)) 2))

end Closure

namespace Roots
variable (a : Roots x)

theorem original_mem :
    a.w ∈ a.baseField ∧ a.ze ∈ a.baseField ∧ a.z0 ∈ a.baseField ∧
    a.z1 ∈ a.baseField ∧ a.z2 ∈ a.baseField := by
  have h4 : a.L4 ≤ a.baseField := le_enlarge _ _
  have h3 : a.L3 ≤ a.baseField := (le_enlarge _ _).trans h4
  have h2 : a.L2 ≤ a.baseField := (le_enlarge _ _).trans h3
  have h1 : a.L1 ≤ a.baseField := (le_enlarge _ _).trans h2
  exact ⟨h1 a.w_mem,h2 (mem_enlarge _ _),h3 (mem_enlarge _ _),h4 (mem_enlarge _ _),
    mem_enlarge _ _⟩

theorem translated_mem :
    a.u ∈ a.baseField ∧ a.v ∈ a.baseField ∧ a.r ∈ a.baseField ∧ a.s ∈ a.baseField := by
  obtain ⟨hw,he,h0,h1,h2⟩ := a.original_mem
  have hd := contains_rational a.baseField (rational_D x)
  have he1 (c : C1) : a.e1 c ∈ a.baseField := pair_mem (eval_mem _) hw c
  have hu : a.u ∈ a.baseField := translate_mem hd he (he1 n1)
  have he2 (c : C2) : a.e2 c ∈ a.baseField := pair_mem he1 hu c
  have hv : a.v ∈ a.baseField := translate_mem hd h0 (he2 n2)
  have he3 (c : C3) : a.e3 c ∈ a.baseField := pair_mem he2 hv c
  have hr : a.r ∈ a.baseField := translate_mem hw h1 (he3 n3)
  have he4 (c : C4) : a.e4 c ∈ a.baseField := pair_mem he3 hr c
  have hs : a.s ∈ a.baseField := translate_mem hu h2 (he4 n4)
  exact ⟨hu,hv,hr,hs⟩

theorem degree (ht : Transcendental k x) :
    finrank (rational x) a.baseField = 32 := by
  letI := a.bound.finite
  exact le_antisymm a.bound.le (a.degree_lower ht a.baseField a.translated_mem.2.2.2)

theorem primitive (ht : Transcendental k x) :
    IntermediateField.adjoin (rational x) {a.s} = a.baseField := by
  letI := a.bound.finite
  have h : IntermediateField.adjoin (rational x) {a.s} ≤ a.baseField :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr a.translated_mem.2.2.2)
  letI : FiniteDimensional (rational x) (IntermediateField.adjoin (rational x) {a.s}) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
      (IntermediateField.inclusion h).injective
  apply IntermediateField.eq_of_le_of_finrank_le h
  rw [a.degree ht]
  exact a.degree_lower ht _ (IntermediateField.mem_adjoin_simple_self _ _)

/-- This degree calculation uses no genus or class field assumptions. -/
theorem field_spec (ht : Transcendental k x) :
    FiniteDimensional (rational x) a.baseField ∧
    Algebra.IsSeparable (rational x) a.baseField ∧
    finrank (rational x) a.baseField = 32 ∧
    IntermediateField.adjoin (rational x) {a.s} = a.baseField :=
  ⟨a.bound.finite,a.bound.sep,a.degree ht,a.primitive ht⟩

end Roots

theorem exists_binary_field [IsAlgClosed K] (ht : Transcendental k x) :
    ∃ a : Roots x, FiniteDimensional (rational x) a.baseField ∧
      Algebra.IsSeparable (rational x) a.baseField ∧
      finrank (rational x) a.baseField = 32 ∧
      IntermediateField.adjoin (rational x) {a.s} = a.baseField := by
  obtain ⟨a⟩ := roots_exist x (D_ne_zero ht)
  exact ⟨a,a.field_spec ht⟩

end
end UnitDistance.Ihara.Seed
