module

public import UnitDistance.Ihara.SeedTable
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

/-!
# Coordinates of the degree-32 extension

The evaluation range contains the five generators and is a subalgebra.
Its elements are algebraic over the rational field, so this range is
already a field. The degree count gives uniqueness of the coordinates.
-/
namespace UnitDistance.Ihara.Seed
open Residue Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {F K : Type} [Field F] [Field K]

theorem step_mem [Algebra F K] {M : Type} {L : IntermediateField F K}
    {f : M → K} (hf : ∀ z, f z ∈ L) {y : K} (hy : y ∈ L) (c : Double M) :
    Residue.step f y c ∈ L := add_mem (hf _) (mul_mem (hf _) hy)

variable [CharP K 2] [Algebra k K] {x : K}

namespace Roots
variable (u : Roots x)

def form : Block (rational x) →ₗ[rational x] K :=
  rows (Algebra.linearMap (rational x) K) u.y u.ze u.z0 u.z1 u.z2

theorem y_mem : u.y ∈ u.baseField :=
  div_mem u.original_mem.1 (contains_rational _ (rational_D x))

theorem form_mem (c : Block (rational x)) : u.form c ∈ u.baseField := by
  obtain ⟨_,he,ha,hb,hc⟩ := u.original_mem
  have h (q : rational x) : algebraMap (rational x) K q ∈ u.baseField :=
    u.baseField.algebraMap_mem q
  exact step_mem (step_mem (step_mem (step_mem (step_mem h u.y_mem) he) ha) hb) hc c

def encode : Block (rational x) →ₗ[rational x] u.baseField :=
  u.form.codRestrict u.baseField.toSubmodule u.form_mem

theorem field_le (L : IntermediateField (rational x) K) (hy : u.y ∈ L)
    (he : u.ze ∈ L) (ha : u.z0 ∈ L) (hb : u.z1 ∈ L) (hc : u.z2 ∈ L) :
    u.baseField ≤ L := by
  have hw : u.w ∈ L := by
    rw [← u.recover_w]
    exact mul_mem (contains_rational _ (rational_D x)) hy
  have h (z : K) (hz : z ∈ L) : IntermediateField.adjoin (rational x) {z} ≤ L :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hz)
  exact sup_le (sup_le (sup_le (sup_le (h _ hw) (h _ he)) (h _ ha)) (h _ hb)) (h _ hc)

theorem onto : Function.Surjective u.encode := by
  let S := (⊥ : Subalgebra (rational x) K)
  have hx : x ∈ S := S.algebraMap_mem ⟨x,rational_x x⟩
  have hv : (D x)⁻¹ ∈ S := S.algebraMap_mem ⟨_,inv_mem (rational_D x)⟩
  have hf : Set.range (algebraMap (rational x) K) = S := rfl
  obtain ⟨T,hT,_,hy,he,ha,hb,hc⟩ := u.table.range S hf hx hv
  change Set.range u.form = T at hT
  letI := u.bound.finite
  have ht : T.IsAlgebraic := by
    intro z hz
    obtain ⟨c,rfl⟩ := show z ∈ Set.range u.form by rw [hT]; exact hz
    exact ((IsIntegral.of_finite (rational x) (u.encode c)).map u.baseField.val).isAlgebraic
  have hle : u.baseField ≤ ht.toIntermediateField := u.field_le _ hy he ha hb hc
  intro z
  obtain ⟨c,hc'⟩ := show z.val ∈ Set.range u.form by rw [hT]; exact hle z.property
  exact ⟨c,Subtype.ext hc'⟩

theorem bijective (ht : Transcendental k x) : Function.Bijective u.encode := by
  letI := u.bound.finite
  have h : finrank (rational x) (Block (rational x)) = finrank (rational x) u.baseField := by
    rw [rows_rank,Module.finrank_self,u.degree ht,mul_one]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mpr u.onto,u.onto⟩

def basis (ht : Transcendental k x) : Block (rational x) ≃ₗ[rational x] u.baseField :=
  LinearEquiv.ofBijective _ (u.bijective ht)

theorem form_inj (ht : Transcendental k x) : Function.Injective u.form :=
  fun _ _ h => (u.bijective ht).1 (Subtype.ext h)

end Roots
end
end UnitDistance.Ihara.Seed
