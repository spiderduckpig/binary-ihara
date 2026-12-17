module

public import Ihara.PowerBasis

@[expose] public section

/-!
# The binary affine lattice at a prime step

The affine order of the new field is the direct sum of the old order
and its product with the primitive. Both are viewed in the same
separable closure, to make comparison with local embeddings immediate.
-/

namespace Ihara.Cover
noncomputable section
set_option autoImplicit false
open asClosure Polynomial

variable {p : ℕ} {O K Ω : Type} [CommRing O] [Field K] [Field Ω]
    [Algebra O K] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω]
    [Fact p.Prime] [CharP Ω p] [IsSepClosed Ω] [IsGalois K Ω]
    {I : Type} {P : I → Type} [∀ i, Group (P i)]

section

variable {A : Places (GroupOfCover p O K Ω) P} (C : Cover A p) (H : Subgroup C.G)

def affineOrder : Subring Ω :=
  (subfield C H).toSubalgebra.toSubring ⊓ (integralClosure O Ω).toSubring

variable [Module (ZMod p) Ω]

def lattice : Submodule (ZMod p) Ω :=
  AddSubgroup.toZModSubmodule p (C.affineOrder H).toAddSubgroup

theorem lattice_iff (x : Ω) :
    x ∈ C.lattice H ↔ x ∈ subfield C H ∧ IsIntegral O x := Iff.rfl

end

namespace Primitive

variable [CharP Ω 2] {A : Places (GroupOfCover 2 O K Ω) P}
    {C : Cover A 2} {H : Subgroup C.G} {χ : H →* Multiplicative (ZMod 2)}
    {z : Ω} (hz : C.Primitive H χ z) (ho : Function.Surjective χ)

include hz ho in
theorem binary_span {x : Ω} (hx : x ∈ subfield C (nextSubgroup H χ)) :
    ∃ a b : Ω, a ∈ subfield C H ∧ b ∈ subfield C H ∧ a+b*z = x ∧
      (IsIntegral O x → IsIntegral O a ∧ IsIntegral O b) := by
  obtain ⟨f,hf,he,hm,hi⟩ := hz.polynomial ho hx
  refine ⟨f.coeff 0,f.coeff 1,hm 0,hm 1,?_,fun h => ⟨hi h 0,hi h 1⟩⟩
  rw [eval_eq_sum_range' hf] at he
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    pow_zero,mul_one,pow_one] using he

include hz ho in
theorem binary_unique {a b c d : Ω} (ha : a ∈ subfield C H) (hb : b ∈ subfield C H)
    (hc : c ∈ subfield C H) (hd : d ∈ subfield C H)
    (he : a + b*z = c + d*z) : a = c ∧ b = d := by
  obtain ⟨σ,hs,hz'⟩ := hz.translate ho
  have diff (u v : Ω) (hu : u ∈ subfield C H) (hv : v ∈ subfield C H) :
      σ (u+v*z) - (u+v*z) = v := by
    rw [map_add,map_mul,(C.fixed_iff _ _).mp hu σ hs,(C.fixed_iff _ _).mp hv σ hs,
      add_sub_add_left_eq_sub,← mul_sub,hz',mul_one]
  have h := diff a b ha hb
  rw [he,diff c d hc hd] at h
  exact ⟨add_right_cancel (he.trans (by rw [h])),h.symm⟩

variable [Module (ZMod 2) Ω]

include hz in
theorem combine_mem (a b : C.lattice H) :
    a.val + b.val * z ∈ C.lattice (nextSubgroup H χ) := by
  obtain ⟨ha,ha'⟩ := (C.lattice_iff H _).mp a.property
  obtain ⟨hb,hb'⟩ := (C.lattice_iff H _).mp b.property
  apply (C.lattice_iff _ _).mpr
  exact ⟨(subfield C _).add_mem (C.layer_le H χ ha)
    ((subfield C _).mul_mem (C.layer_le H χ hb) hz.mem),ha'.add (hb'.mul hz.integral)⟩

def combine (hz : C.Primitive H χ z) :
    C.lattice H × C.lattice H →ₗ[ZMod 2] C.lattice (nextSubgroup H χ) :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := fun u => ⟨u.1.val + u.2.val * z,hz.combine_mem u.1 u.2⟩
      map_zero' := Subtype.ext (by change (0 : Ω) + 0 * z = 0; simp)
      map_add' := fun a b => Subtype.ext (by
        change a.1.val + b.1.val + (a.2.val + b.2.val) * z =
          a.1.val + a.2.val * z + (b.1.val + b.2.val * z)
        ring) }

include ho in
theorem bijective : Function.Bijective hz.combine := by
  constructor
  · intro u v he
    have h := hz.binary_unique ho ((C.lattice_iff H _).mp u.1.property).1
      ((C.lattice_iff H _).mp u.2.property).1 ((C.lattice_iff H _).mp v.1.property).1
      ((C.lattice_iff H _).mp v.2.property).1 (congrArg Subtype.val he)
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · intro x
    obtain ⟨hx,hi⟩ := (C.lattice_iff _ _).mp x.property
    obtain ⟨a,b,ha,hb,he,hi'⟩ := hz.binary_span ho hx
    exact ⟨(⟨a,(C.lattice_iff H _).mpr ⟨ha,(hi' hi).1⟩⟩,
      ⟨b,(C.lattice_iff H _).mpr ⟨hb,(hi' hi).2⟩⟩),Subtype.ext he⟩

def affineEquiv (hz : C.Primitive H χ z) (ho : Function.Surjective χ) :
    (C.lattice H × C.lattice H) ≃ₗ[ZMod 2] C.lattice (nextSubgroup H χ) :=
  LinearEquiv.ofBijective hz.combine (hz.bijective ho)

theorem affineEquiv_apply (a b : C.lattice H) :
    (hz.affineEquiv ho (a,b)).val = a.val + b.val*z := rfl

end Primitive
end
end Ihara.Cover
