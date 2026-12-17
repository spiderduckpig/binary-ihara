module

public import Ihara.LocalModel
public import Ihara.BranchCount

@[expose] public section

/-!
# Evaluation on concrete local fields

The chosen finite local model can be used in place of the abstract fixed
field throughout the tuple construction. Evaluation on representatives
gives a product decomposition in the model, compatible with the group
action, diagonal embeddings and the primitive.
-/

namespace Ihara
noncomputable section
set_option autoImplicit false
open Tuples asClosure

namespace PlaceData.Concrete
variable {p : ℕ} [Fact p.Prime] {K Ω P : Type} [Field K] [Field Ω]
    [Algebra K Ω] [Group P] {D : PlaceData p K Ω P}
    {E : Type} [Field E] [Algebra D.F E] {a : P ≃* Gal(E/D.F)}
    (M : D.Concrete a)

def emb : E →ₐ[D.F] D.Ψ := D.realization.val.comp M.iso.toAlgHom

theorem commute (σ : Gal(D.Ψ/D.F)) (x : E) : M.emb (a (D.e σ) x) = σ (M.emb x) := by
  change (M.iso (a (D.e σ) x)).val = _
  rw [M.action,D.localAut_apply]
  rfl

end PlaceData.Concrete

namespace Cover
variable {O K Ω : Type} [CommRing O] [Field K] [Field Ω]
    [Algebra O K] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω]
    [IsSepClosed Ω] [IsGalois K Ω]
    {I : Type} {P : I → Type} [∀ i, Group (P i)]
variable {p : ℕ} [Fact p.Prime] [CharP Ω p]
    {D : ∀ i, PlaceData p K Ω (P i)} (C : Cover (PlaceData.places O D) p)
    (H : Subgroup C.G) (χ : H →* Multiplicative (ZMod p)) (i : I)
    {E : Type} [Field E] [Algebra (D i).F E] {a : P i ≃* Gal(E/(D i).F)}
    (M : PlaceData.Concrete (D i) a)

def modelValue (q : C.G ⧸ H) : C.tuples H i →ₐ[(D i).F] E :=
  M.iso.symm.toAlgHom.comp
    { toFun t := ⟨t.val q,C.tuple_fixed H i t q⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl
      commutes' _ := rfl }

theorem modelValue_emb (q : C.G ⧸ H) (t : C.tuples H i) :
    M.emb (C.modelValue H i M q t) = t.val q := by
  change (M.iso (M.iso.symm ⟨t.val q,C.tuple_fixed H i t q⟩)).val = _
  rw [M.iso.apply_symm_apply]

theorem modelValue_action (q : C.G ⧸ H) (t : C.tuples H i) (u : P i) :
    a u (C.modelValue H i M q t) = C.modelValue H i M (C.f i u • q) t := by
  obtain ⟨σ,rfl⟩ := (D i).onto u
  apply (show Function.Injective M.emb from M.emb.injective)
  rw [M.commute,C.modelValue_emb,C.modelValue_emb]
  exact t.property σ q

def modelField (a : P i ≃* Gal(E/(D i).F)) (q : C.G ⧸ H) : IntermediateField (D i).F E :=
  IntermediateField.fixedField ((C.localStab H i q).map a.toMonoidHom)

theorem modelField_iff (a : P i ≃* Gal(E/(D i).F)) (q : C.G ⧸ H) (x : E) :
    x ∈ C.modelField H i a q ↔ ∀ u : C.localStab H i q, a u.val x = x := by
  rw [modelField,IntermediateField.mem_fixedField_iff]
  exact ⟨fun h u => h _ ⟨u.val,u.property,rfl⟩, by
    rintro h _ ⟨u,hu,rfl⟩
    exact h ⟨u,hu⟩⟩

theorem modelValue_mem (q : C.G ⧸ H) (t : C.tuples H i) :
    C.modelValue H i M q t ∈ C.modelField H i a q := by
  rw [C.modelField_iff]
  intro u
  rw [C.modelValue_action,(C.localStab_iff H i q u.val).mp u.property]

theorem modelField_mem (q : C.G ⧸ H) (x : E) :
    M.iso x ∈ C.branchField H i q ↔ x ∈ C.modelField H i a q := by
  rw [C.branchField_iff,C.modelField_iff]
  simp only [← M.action,EmbeddingLike.apply_eq_iff_eq]
  exact ⟨fun h u => h u.val u.property,fun h u hu => h ⟨u,hu⟩⟩

def compareBranch (q : C.G ⧸ H) : C.modelField H i a q ≃ₐ[(D i).F] C.branchField H i q where
  toFun x := ⟨M.iso x.val,(C.modelField_mem H i M q _).mpr x.property⟩
  invFun x := ⟨M.iso.symm x.val,(C.modelField_mem H i M q _).mp (by
    rw [M.iso.apply_symm_apply]
    exact x.property)⟩
  left_inv x := Subtype.ext (M.iso.symm_apply_apply x.val)
  right_inv x := Subtype.ext (M.iso.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add M.iso x.val y.val)
  map_mul' x y := Subtype.ext (map_mul M.iso x.val y.val)
  commutes' x := Subtype.ext (M.iso.commutes x)

def modelProduct : C.tuples H i ≃ₐ[(D i).F]
    (∀ j : C.Branches H i, C.modelField H i a (point (C.localMap i) (C.G ⧸ H) j)) :=
  (Tuples.product (C.localMap i) (C.G ⧸ H)).trans (AlgEquiv.piCongrRight fun j =>
    let q := point (C.localMap i) (C.G ⧸ H) j
    ((C.identifyBranch H i q).symm.trans (C.compareBranch H i M q).symm))

theorem modelProduct_apply (t : C.tuples H i) (j : C.Branches H i) :
    (C.modelProduct H i M t j).val = C.modelValue H i M (point (C.localMap i) (C.G ⧸ H) j) t :=
  rfl

def modelEmbedding (q : C.G ⧸ H) : subfield C H →+* E :=
  (C.modelValue H i M q).toRingHom.comp (C.diagonal H i)

theorem modelEmbedding_base (q : C.G ⧸ H) (x : K) :
    C.modelEmbedding H i M q (algebraMap K (subfield C H) x) =
      algebraMap (D i).F E ((D i).square.loc x) := by
  apply (show Function.Injective M.emb from M.emb.injective)
  rw [M.emb.commutes]
  exact (C.modelValue_emb H i M q _).trans (C.embedding_base H i q x)

theorem modelEmbedding_injective : Function.Injective (C.modelEmbedding H i M) := by
  intro q r h
  apply C.embedding_injective H i
  ext x
  exact ((C.modelValue_emb H i M q (C.diagonal H i x)).symm.trans
    (congrArg M.emb (DFunLike.congr_fun h x))).trans (C.modelValue_emb H i M r _)

namespace Primitive
variable {C H χ} {z : Ω} (hz : C.Primitive H χ z)

def modelRoot (hz : C.Primitive H χ z) (q : C.G ⧸ H) : E := M.iso.symm (hz.localRoot i q)

theorem modelRoot_action [CharP E p] (q : C.G ⧸ H) (u : C.localStab H i q) :
    a u.val (hz.modelRoot i M q) - hz.modelRoot i M q =
      ZMod.castHom (m := p) dvd_rfl E (C.localChar H χ i q u).toAdd := by
  apply M.iso.injective
  rw [map_sub,M.action,modelRoot,M.iso.apply_symm_apply,hz.localRoot_action]
  obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective (C.localChar H χ i q u).toAdd
  rw [← hn,map_natCast,map_natCast,map_natCast]

end Primitive
end Cover
end
end Ihara
