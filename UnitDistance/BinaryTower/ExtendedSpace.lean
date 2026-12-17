module

public import UnitDistance.BinaryTower.MultiplicativeSolution
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

/-! Detect membership in the extended filtration on a vector by testing
all binary forms that vanish at that level. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable {R : Type*} [Ring R] {I : Type*} [Fintype I] {M A : Type*} [Field M]
    [Ring A] [Algebra M A] (b : Frame I R) (ι : R →+* A)

def extSpace (M : Type*) [Field M] [Algebra M A] (ι : R →+* A) (U : AddSubgroup R) :
    Submodule M A := Submodule.span M (ι '' (U : Set R))

theorem base_mem (M : Type*) [Field M] [Algebra M A] {U : AddSubgroup R} {z : R}
    (h : z ∈ U) : ι z ∈ extSpace M ι U :=
  Submodule.subset_span ⟨z,h,rfl⟩

theorem projection [CharP R 2] (U : AddSubgroup R) :
    ∃ a : R →+ R, (∀ r, a r ∈ U) ∧ (∀ r ∈ U, a r = r) := by
  letI : Algebra k R := ZMod.algebra _ _
  let S := AddSubgroup.toZModSubmodule 2 U
  obtain ⟨f,hf⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  refine ⟨(S.subtype.comp f).toAddMonoidHom,fun r => (f r).property,fun r hr => ?_⟩
  have hh := LinearMap.congr_fun hf (⟨r,hr⟩ : S)
  exact congrArg Subtype.val hh

def Frame.packHom : ((R →+ k) →+ M) →+ A where
  toFun p := b.pack p ι.toAddMonoidHom
  map_zero' := by simp [Frame.pack]
  map_add' p q := by simp [Frame.pack,add_smul,sum_add_distrib]

theorem pack_mem [CharP R 2] (U : AddSubgroup R) (p : (R →+ k) →+ M)
    (h : ∀ f : R →+ k, (∀ z ∈ U, f z = 0) → p f = 0) :
    b.packHom ι p ∈ extSpace M ι U := by
  obtain ⟨a,ha,hf⟩ := projection U
  have he : p = Frame.pull p a := by
    apply AddMonoidHom.ext
    intro f
    have hh := h (f - f.comp a) (fun z hz => by simp [hf z hz])
    rw [map_sub,sub_eq_zero] at hh
    exact hh
  change b.pack p ι.toAddMonoidHom ∈ _
  rw [he,Frame.natural]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (base_mem ι M (ha _)))

variable [CharP M 2]

def atom (r : R) (u : M) : (R →+ k) →+ M where
  toFun f := u * (ZMod.castHom (by decide : 2 ∣ 2) M) (f r)
  map_zero' := by simp
  map_add' f g := by simp [mul_add]

theorem atom_apply (r : R) (u : M) (f : R →+ k) :
    atom r u f = if f r = 1 then u else 0 := by
  rcases binary (f r) with h|h <;> simp [atom,h]

theorem pack_atom (r : R) (u : M) : b.packHom ι (atom r u) = u • ι r := by
  change b.pack _ _ = _
  conv => rhs; rw [← b.expand r,map_sum,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [atom_apply]
  split <;> simp

end
end UnitDistance.BinaryTower.Slope.Coordinates
