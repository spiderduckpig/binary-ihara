module

public import Ihara.Affine
public import Ihara.Tower
public import Ihara.LocalClasses

@[expose] public section

/-!
# Realization of group quotients by finite field extensions

The ambient field is a separable closure of the fraction field of O.
Inertia at an affine place acts trivially on the Artin–Schreier ring,
as witnessed by any compatible residue homomorphism. At the remaining
places the prescribed local kernels act trivially by construction.
-/

namespace Ihara

open Module
noncomputable section
set_option autoImplicit false

namespace Resolution

variable {k Γ R : Type} [Field k] [Group Γ] [TopologicalSpace Γ] [CommRing R]
    (E : Resolution k Γ R)

theorem inertia_trivial [Fintype k] (hg : E.Generated) (x : Γ)
    {S : Type} [CommRing S] [Nontrivial S] (r : R →+* S)
    (h : ∀ z, r (E.act x z) = r z) : E.quotient x = 1 := by
  have he (a : R) : E.act x a = a := by
    classical
    obtain ⟨s,_,hd,hs⟩ := E.finite_detects hg {a}
    apply hd x _ a (hs a (Finset.mem_singleton_self _))
    intro z _ hz
    have hh := hz.map r
    rw [map_sub,h,sub_self] at hh
    exact not_isUnit_zero hh
  apply E.effective_faithful
  intro a
  rw [effective_apply,E.effective.identity,he]

end Resolution

namespace asClosure

variable {p : ℕ} {O K Ω : Type} [CommRing O] [Field K] [Field Ω]
    [Algebra O K] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω]
    [Fact p.Prime] [CharP Ω p] [IsSepClosed Ω] [IsGalois K Ω]
    {I : Type} {P : I → Type} [∀ i, Group (P i)]

structure Admissible (A : Places (GroupOfCover p O K Ω) P) (L : IntermediateField K Ω) : Prop where
  finite : FiniteDimensional K L
  galois : IsGalois K L
  degree : ∃ e : ℕ, finrank K L = p ^ e
  affine : ∀ (σ : Gal(Ω/K)) (S : Type) [CommRing S] [Nontrivial S]
    (r : asClosure p O Ω →+* S),
    (∀ z, r ((absolute p O K Ω).act σ z) = r z) → ∀ z ∈ L, σ z = z
  localKernel : ∀ i x, A.e i x = 1 → ∀ σ : Gal(Ω/K),
    (absolute p O K Ω).quotient σ = A.r i x → ∀ z ∈ L, σ z = z

variable {A : Places (GroupOfCover p O K Ω) P}

def subfield (C : Cover A p) (H : Subgroup C.G) : IntermediateField K Ω :=
  IntermediateField.fixedField (H.comap (C.ρ.comp (absolute p O K Ω).quotient))

theorem realize_bot (C : Cover A p) :
    Admissible A (subfield C ⊥) ∧ finrank K (subfield C ⊥) = Fintype.card C.G := by
  rw [subfield,MonoidHom.comap_bot]
  let E := absolute p O K Ω
  let f := C.ρ.comp E.quotient
  have hf : Function.Surjective f := C.onto.comp E.quotient_onto
  have hl : IsLocallyConstant f := C.lc.comp_continuous E.quotient_continuous
  have ho : IsOpen (f.ker : Set Gal(Ω/K)) := hl {1}
  let N : ClosedSubgroup Gal(Ω/K) := ⟨f.ker,f.ker.isClosed_of_isOpen ho⟩
  let L := IntermediateField.fixedField f.ker
  have he : L.fixingSubgroup = f.ker := InfiniteGalois.fixingSubgroup_fixedField N
  have hfg := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mp
    (by rw [he]; exact ⟨ho,MonoidHom.normal_ker f⟩)
  have hd : finrank K L = Fintype.card C.G := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,he,Subgroup.index_eq_card]
    exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv).trans
      Nat.card_eq_fintype_card
  refine ⟨⟨hfg.1,hfg.2,?_,?_,?_⟩,hd⟩
  · obtain ⟨n,hn⟩ := C.isP.exists_card_eq
    exact ⟨n,hd.trans (Nat.card_eq_fintype_card.symm.trans hn)⟩
  · intro σ S _ _ r hr
    apply (IntermediateField.mem_fixingSubgroup_iff L σ).mp
    rw [he]
    exact MonoidHom.mem_ker.mpr (show C.ρ (E.quotient σ) = 1 by
      rw [E.inertia_trivial (generated p O K Ω) σ r hr,map_one])
  · intro i x hx σ hs
    apply (IntermediateField.mem_fixingSubgroup_iff L σ).mp
    rw [he]
    apply MonoidHom.mem_ker.mpr
    change C.ρ ((absolute p O K Ω).quotient σ) = 1
    rw [hs,← C.agrees i x,hx,map_one]

theorem realize (C : Cover A p) :
    ∃ L : IntermediateField K Ω, Admissible A L ∧ finrank K L = Fintype.card C.G :=
  ⟨_,realize_bot C⟩

theorem fields_of_unbounded (hu : Unbounded A p) (m : ℕ) :
    ∃ L : IntermediateField K Ω, Admissible A L ∧ m < finrank K L := by
  obtain ⟨C,hC⟩ := hu m
  obtain ⟨L,hL,hd⟩ := realize C
  exact ⟨L,hL,hd.symm ▸ hC⟩

variable [IsDomain O] [IsIntegrallyClosed O] [IsFractionRing O K]
    [CharP O p] [Module (ZMod p) O] [Fintype I] [∀ i, Fintype (P i)]

/-- The geometric input consists of local class maps, finite codimension
of attainable principal parts and a rational evaluation on O. -/
theorem fields_of_local_data
    (C : ∀ i, LocalClasses (ZMod p) O (chars (ZMod p) (A.H i)) (model p O K Ω).L)
    (ha : ∀ a i, resScalar (ZMod p) A.r A.continuous ((model p O K Ω).character a) i =
      (C i).classMap ((C i).loc a))
    (u : ZMod p →ₗ[ZMod p] O) (ev : O →ₗ[ZMod p] ZMod p)
    (hu : ∀ a, ev (u a) = a) (he : ∀ a, ev ((model p O K Ω).L a) = 0)
    (hc : ∀ a, (model p O K Ω).principal C (u a) = 0)
    [FiniteDimensional (ZMod p)
      ((∀ i, (C i).W) ⧸ ((model p O K Ω).principal C).range)]
    {c : ℕ} (hcost : Fintype.card I ≤ c+1) (hd : Deficit (ZMod p) P c) (m : ℕ) :
    ∃ L : IntermediateField K Ω, Admissible A L ∧ m < finrank K L := by
  have h := (model p O K Ω).restriction_loss C A.r A.continuous ha u ev hu he hc hcost
  exact fields_of_unbounded (unbounded_of_deficit h (vanishing p O K Ω) hd) m

end asClosure
end
end Ihara
