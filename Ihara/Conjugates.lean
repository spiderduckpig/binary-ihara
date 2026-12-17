module

public import Ihara.Layers
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-!
# Embeddings indexed by left cosets

The finite quotient acts on the embeddings of its fixed fields. A lift
of a representative gives the corresponding embedding into the chosen
separable closure. It is independent of both choices.
-/

namespace Ihara.Cover
noncomputable section
set_option autoImplicit false

open asClosure

variable {p : ℕ} {O K Ω : Type} [CommRing O] [Field K] [Field Ω]
    [Algebra O K] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω]
    [Fact p.Prime] [CharP Ω p] [IsSepClosed Ω] [IsGalois K Ω]
    {I : Type} {P : I → Type} [∀ i, Group (P i)]
    {A : Places (GroupOfCover p O K Ω) P} (C : Cover A p)

def representative (g : C.G) : Gal(Ω/K) := (C.action_surj g).choose

theorem represents (g : C.G) : C.actionMap (C.representative g) = g :=
  (C.action_surj g).choose_spec

variable (H : Subgroup C.G)

theorem coset_eq_iff (s t : Gal(Ω/K)) :
    (QuotientGroup.mk (C.actionMap s) : C.G ⧸ H) = QuotientGroup.mk (C.actionMap t) ↔
      ∀ z ∈ subfield C H, s z = t z := by
  rw [QuotientGroup.eq,← map_inv,← map_mul]
  change (s⁻¹ * t) ∈ H.comap C.actionMap ↔ _
  rw [← C.subfield_factors H,IntermediateField.mem_fixingSubgroup_iff]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro _
  change s.symm (t z) = z ↔ s z = t z
  rw [s.symm_apply_eq,eq_comm]

def conjugate (q : C.G ⧸ H) : subfield C H →ₐ[K] Ω :=
  (C.representative q.out).toAlgHom.comp (subfield C H).val

theorem conjugate_actionMap (s : Gal(Ω/K)) (z : subfield C H) :
    C.conjugate H (QuotientGroup.mk (C.actionMap s)) z = s z.val := by
  apply (C.coset_eq_iff H _ s).mp _ z.val z.property
  rw [C.represents,QuotientGroup.out_eq']

theorem conjugate_mk (g : C.G) (z : subfield C H) :
    C.conjugate H (QuotientGroup.mk g) z = C.representative g z.val := by
  simpa only [C.represents] using C.conjugate_actionMap H (C.representative g) z

theorem conjugate_injective : Function.Injective (C.conjugate H) := by
  intro a b he
  have h : (QuotientGroup.mk (C.actionMap (C.representative a.out)) : C.G ⧸ H) =
      QuotientGroup.mk (C.actionMap (C.representative b.out)) :=
    (C.coset_eq_iff H _ _).mpr fun z hz => DFunLike.congr_fun he ⟨z,hz⟩
  simpa only [C.represents,QuotientGroup.out_eq'] using h

theorem conjugate_smul (s : Gal(Ω/K)) (q : C.G ⧸ H) (z : subfield C H) :
    C.conjugate H (C.actionMap s • q) z = s (C.conjugate H q z) := by
  induction q using QuotientGroup.induction_on with
  | _ g =>
    rw [C.conjugate_mk]
    have h := C.conjugate_actionMap H (s * C.representative g) z
    rw [map_mul,C.represents] at h
    exact h

end
end Ihara.Cover
