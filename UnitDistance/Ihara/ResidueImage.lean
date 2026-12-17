module

public import UnitDistance.Ihara.ResidueFields
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

/-!
# Independence of residue conditions

Each geometric point gives a character of the image algebra, even when
the residue field is larger than the field of the parameter. Character
independence then gives the full binary dimension.
-/
namespace UnitDistance.Ihara.Residue
open Seed Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {I K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]

def character (S : Subalgebra (ZMod 2) (I → K)) (i : I) (m : ℕ) :
    S →ₐ[ZMod 2] K where
  __ := (iterateFrobenius K 2 m).comp ((Pi.evalRingHom _ i).comp S.val.toRingHom)
  commutes' := by
    intro c
    have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide +kernel
    rcases h c with rfl|rfl <;> simp

theorem char_apply (S : Subalgebra (ZMod 2) (I → K)) (i : I) (m : ℕ) (x : S) :
    character S i m x = x.val i ^ (2^m : ℕ) := rfl

theorem full [Finite I] [Finite K] {d : ℕ} (hc : Nat.card K = 2^d)
    (S : Subalgebra (ZMod 2) (I → K))
    (hi : Function.Injective (fun a : I × Fin d => character S a.1 a.2.val)) :
    S = ⊤ := by
  have hb := (Nat.card_le_card_of_injective _ hi).trans
    (card_algHom_le_finrank (ZMod 2) S K)
  rw [Nat.card_prod,Nat.card_fin] at hb
  have hm : Nat.card (I → K) ≤ Nat.card S := by
    rw [Nat.card_fun,hc,← pow_mul,mul_comm,Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=S),
      Nat.card_zmod]
    exact Nat.pow_le_pow_right (by decide) hb
  apply top_unique
  intro x _
  have hin : Function.Injective (fun y : S => y.val) := Subtype.val_injective
  obtain ⟨y,rfl⟩ := (hin.bijective_of_nat_card_le hm).2 x
  exact y.property

theorem full_fiber [Finite I] [Finite K] {d : ℕ} (hc : Nat.card K = 2^d)
    {r : I → Row K} (hr : Fiber r d) (S : Subalgebra (ZMod 2) (I → K))
    (hx : (fun i => (r i).x) ∈ S) (hw : (fun i => (r i).w) ∈ S)
    (he : (fun i => (r i).ze) ∈ S) (ha : (fun i => (r i).z0) ∈ S)
    (hb : (fun i => (r i).z1) ∈ S) (hg : (fun i => (r i).z2) ∈ S) : S = ⊤ := by
  apply full hc
  intro a b h
  have H (z : I → K) (hz : z ∈ S) :
      z a.1 ^ (2^a.2.val : ℕ) = z b.1 ^ (2^b.2.val : ℕ) :=
    DFunLike.congr_fun h (⟨z,hz⟩ : S)
  exact hr.geometric_injective (Row.ext (H _ hx) (H _ hw) (H _ he)
    (H _ ha) (H _ hb) (H _ hg))

section Pair
variable {R A : Type} [Field R] [CommRing A] [Algebra R A] (S : Subalgebra R A)
  (y : A) (hy : y^2 + y ∈ S)

def extend (hy : y^2 + y ∈ S) : Subalgebra R A where
  carrier := {z | ∃ a b : S, a.val + b.val*y = z}
  algebraMap_mem' c := ⟨⟨_,S.algebraMap_mem c⟩,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by simp only [Subalgebra.coe_add]; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a*c+b*d*⟨_,hy⟩,a*d+b*c-b*d,by
      simp only [Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_sub]; ring⟩

theorem base_le : S ≤ extend S y hy := fun a h => ⟨⟨a,h⟩,0,by simp⟩

theorem gen_mem : y ∈ extend S y hy := ⟨0,1,by simp⟩

def pair : S × S → extend S y hy :=
  fun z => ⟨z.1.val + z.2.val*y, z.1,z.2,rfl⟩

theorem pair_onto : Function.Surjective (pair S y hy) := by
  rintro ⟨z,a,b,h⟩
  exact ⟨(a,b),Subtype.ext h⟩

end Pair

section Rank
variable {A : Type} [CommRing A] [Algebra (ZMod 2) A] (S : Subalgebra (ZMod 2) A)
  (y : A) (hy : y^2 + y ∈ S)

theorem rank_bound [Finite A] :
    finrank (ZMod 2) (extend S y hy) ≤ 2 * finrank (ZMod 2) S := by
  have h := Nat.card_le_card_of_surjective _ (pair_onto S y hy)
  rw [Nat.card_prod,Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=S),
    Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=extend S y hy),Nat.card_zmod,
    ← pow_add,← two_mul] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem pair_bijective [Finite A]
    (h : 2 * finrank (ZMod 2) S ≤ finrank (ZMod 2) (extend S y hy)) :
    Function.Bijective (pair S y hy) := by
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  refine ⟨pair_onto S y hy,?_⟩
  rw [Nat.card_prod,Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=S),
    Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=extend S y hy),
    Nat.card_zmod,← pow_add,← two_mul,
    le_antisymm h (rank_bound S y hy)]

end Rank
end
end UnitDistance.Ihara.Residue
