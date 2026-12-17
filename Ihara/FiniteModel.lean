module

public import Ihara.LocalTuples

@[expose] public section

/-!
# Passing from absolute stabilizers to the prescribed local groups

The fixed field of the local kernel realizes the prescribed group.
On this field the stabilizer in the finite local group has the same
fixed elements as the full stabilizer acting on the separable closure.
-/

namespace Ihara
noncomputable section
set_option autoImplicit false
open Module asClosure

namespace PlaceData

variable {p : ℕ} [Fact p.Prime] {K Ω P : Type} [Field K] [Field Ω]
    [Algebra K Ω] [Group P] (D : PlaceData p K Ω P)

abbrev realization : IntermediateField D.F D.Ψ := IntermediateField.fixedField D.e.ker

theorem fixing : D.realization.fixingSubgroup = D.e.ker := by
  have ho : IsOpen (D.e.ker : Set Gal(D.Ψ/D.F)) := D.lc {1}
  let N : ClosedSubgroup Gal(D.Ψ/D.F) := ⟨D.e.ker,D.e.ker.isClosed_of_isOpen ho⟩
  exact InfiniteGalois.fixingSubgroup_fixedField N

theorem finite_realization : FiniteDimensional D.F D.realization := by
  apply (InfiniteGalois.isOpen_iff_finite _).mp
  rw [D.fixing]
  exact D.lc {1}

theorem realization_degree : finrank D.F D.realization = Nat.card P := by
  have := D.finite_realization
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,D.fixing,Subgroup.index_eq_card]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective D.e D.onto).toEquiv

def localAut : P ≃* Gal(D.realization/D.F) :=
  (QuotientGroup.quotientKerEquivOfSurjective D.e D.onto).symm.trans
    (QuotientGroup.liftEquiv _ (AlgEquiv.restrictNormalHom_surjective D.Ψ)
      (D.fixing.symm.trans D.realization.restrictNormalHom_ker.symm))

theorem localAut_apply (σ : Gal(D.Ψ/D.F)) (x : D.realization) :
    (D.localAut (D.e σ) x).val = σ x.val := by
  let e := QuotientGroup.quotientKerEquivOfSurjective D.e D.onto
  have he : e.symm (D.e σ) = QuotientGroup.mk σ :=
    e.symm_apply_eq.mpr rfl
  unfold localAut
  rw [MulEquiv.trans_apply,he]
  exact AlgEquiv.restrictNormalHom_apply D.realization σ x

end PlaceData

namespace Cover

open Tuples

variable {p : ℕ} {O K Ω : Type} [CommRing O] [Field K] [Field Ω]
    [Algebra O K] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω]
    [Fact p.Prime] [CharP Ω p] [IsSepClosed Ω] [IsGalois K Ω]
    {I : Type} {P : I → Type} [∀ i, Group (P i)]
    {D : ∀ i, PlaceData p K Ω (P i)} (C : Cover (PlaceData.places O D) p)
    (H : Subgroup C.G) (i : I)

def localStab (q : C.G ⧸ H) : Subgroup (P i) :=
  (MulAction.stabilizer C.G q).comap (C.f i)

theorem localStab_iff (q : C.G ⧸ H) (u : P i) :
    u ∈ C.localStab H i q ↔ C.f i u • q = q := Iff.rfl

theorem localStab_mk (g : C.G) (u : P i) :
    u ∈ C.localStab H i (QuotientGroup.mk g) ↔ g⁻¹ * C.f i u * g ∈ H :=
  C.stabilizes_iff H i g u

def branchField (q : C.G ⧸ H) : IntermediateField (D i).F (D i).realization :=
  IntermediateField.fixedField ((C.localStab H i q).map (D i).localAut.toMonoidHom)

theorem branchField_iff (q : C.G ⧸ H) (x : (D i).realization) :
    x ∈ C.branchField H i q ↔ ∀ u ∈ C.localStab H i q, (D i).localAut u x = x := by
  rw [branchField,IntermediateField.mem_fixedField_iff]
  constructor
  · exact fun h u hu => h _ ⟨u,hu,rfl⟩
  · rintro h _ ⟨u,hu,rfl⟩
    exact h _ hu

theorem branch_iff (q : C.G ⧸ H) (x : (D i).realization) :
    x ∈ C.branchField H i q ↔ x.val ∈ fixed (C.localMap i) (C.G ⧸ H) q := by
  rw [C.branchField_iff,Tuples.fixed_iff]
  constructor
  · intro h σ hσ
    rw [← (D i).localAut_apply,h _ hσ]
  · intro h u hu
    obtain ⟨σ,rfl⟩ := (D i).onto u
    apply Subtype.ext
    rw [(D i).localAut_apply]
    exact h σ hu

theorem fixed_mem (q : C.G ⧸ H) {x : (D i).Ψ}
    (h : x ∈ fixed (C.localMap i) (C.G ⧸ H) q) : x ∈ (D i).realization := by
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  intro σ hσ
  apply (Tuples.fixed_iff _ _ _ _).mp h
  have he : C.localMap i σ = 1 := by
    change C.f i ((D i).e σ) = 1
    rw [MonoidHom.mem_ker.mp hσ,map_one]
  rw [he,one_smul]

def identifyBranch (q : C.G ⧸ H) :
    C.branchField H i q ≃ₐ[(D i).F] fixed (C.localMap i) (C.G ⧸ H) q where
  toFun x := ⟨x.val.val,(C.branch_iff H i q _).mp x.property⟩
  invFun x := ⟨⟨x.val,C.fixed_mem H i q x.property⟩,(C.branch_iff H i q _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem branch_degree (q : C.G ⧸ H) :
    finrank (D i).F (C.branchField H i q) = (C.localStab H i q).index := by
  have := (D i).finite_realization
  rw [branchField,IntermediateField.finrank_eq_fixingSubgroup_index,
    IntermediateField.fixingSubgroup_fixedField]
  exact (C.localStab H i q).index_map_equiv (D i).localAut

end Cover
end
end Ihara
