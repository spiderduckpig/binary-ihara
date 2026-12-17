module

public import Ihara.InitialLayer

@[expose] public section

/-!
# Embeddings into branch fields and split slots

The diagonal embedding at a coset lands in the concrete fixed field
of its stabilizer. With trivial local group all cosets index separate
branches and each branch field is the original completion.
-/

namespace Ihara.Cover
noncomputable section
set_option autoImplicit false
open asClosure Tuples Module

variable {O K Ω : Type} [CommRing O] [Field K] [Field Ω]
    [Algebra O K] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω]
    [IsSepClosed Ω] [IsGalois K Ω]
    {I : Type} {P : I → Type} [∀ i, Group (P i)]
variable {p : ℕ} [Fact p.Prime] [CharP Ω p]
    {D : ∀ i, PlaceData p K Ω (P i)} (C : Cover (PlaceData.places O D) p)
    (H : Subgroup C.G) (i : I)
    {E : Type} [Field E] [Algebra (D i).F E] {a : P i ≃* Gal(E/(D i).F)}
    (M : PlaceData.Concrete (D i) a)

def branchEmbedding (q : C.G ⧸ H) : subfield C H →+* C.modelField H i a q :=
  (C.modelEmbedding H i M q).codRestrict _ fun x =>
    C.modelValue_mem H i M q (C.diagonal H i x)

theorem branchEmbedding_val (q : C.G ⧸ H) (x : subfield C H) :
    (C.branchEmbedding H i M q x).val = C.modelEmbedding H i M q x := rfl

theorem branchEmbedding_base (q : C.G ⧸ H) (x : K) :
    C.branchEmbedding H i M q (algebraMap K (subfield C H) x) =
      algebraMap (D i).F (C.modelField H i a q) ((D i).square.loc x) :=
  Subtype.ext (C.modelEmbedding_base H i M q x)

theorem branchEmbedding_diagonal (j : C.Branches H i) (x : subfield C H) :
    C.branchEmbedding H i M (point (C.localMap i) (C.G ⧸ H) j) x =
      C.modelProduct H i M (C.diagonal H i x) j := rfl

include M in
theorem modelField_degree (q : C.G ⧸ H) :
    finrank (D i).F (C.modelField H i a q) = (C.localStab H i q).index :=
  (C.compareBranch H i M q).toLinearEquiv.finrank_eq.trans (C.branch_degree H i q)

include M in
theorem local_aut_fixed (x : E) (hx : ∀ g, a g x = x) :
    x ∈ Set.range (algebraMap (D i).F E) := by
  have h : ∀ σ : Gal((D i).Ψ/(D i).F), σ (M.emb x) = M.emb x := by
    intro σ
    rw [← M.commute,hx]
  obtain ⟨t,ht⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr h
  exact ⟨t,M.emb.injective ((M.emb.commutes t).trans ht)⟩

def baseBranch (q : C.G ⧸ H) (hq : ∀ g, C.f i g • q = q) :
    (D i).F ≃ₐ[(D i).F] C.modelField H i a q :=
  AlgEquiv.ofBijective (Algebra.ofId (D i).F _) (by
    refine ⟨(algebraMap (D i).F (C.modelField H i a q)).injective,?_⟩
    intro x
    obtain ⟨t,ht⟩ := local_aut_fixed i M x.val (fun g =>
      (C.modelField_iff H i a q _).mp x.property ⟨g,hq g⟩)
    exact ⟨t,Subtype.ext ht⟩)

theorem baseBranch_val (q : C.G ⧸ H) (hq : ∀ g, C.f i g • q = q) (x : (D i).F) :
    (C.baseBranch H i M q hq x).val = algebraMap (D i).F E x := rfl

variable [Subsingleton (P i)]

theorem split_fixed (q : C.G ⧸ H) (g : P i) : C.f i g • q = q := by
  rw [Subsingleton.elim g 1,map_one,one_smul]

theorem split_point (q : C.G ⧸ H) :
    point (C.localMap i) (C.G ⧸ H) (branch (C.localMap i) (C.G ⧸ H) q) = q := by
  obtain ⟨σ,hσ⟩ := covers (C.localMap i) (C.G ⧸ H) q
  exact (C.split_fixed H i _ ((D i).e σ)).symm.trans hσ

def splitBranches : (C.G ⧸ H) ≃ C.Branches H i where
  toFun := branch (C.localMap i) (C.G ⧸ H)
  invFun := point (C.localMap i) (C.G ⧸ H)
  left_inv := C.split_point H i
  right_inv := branch_point _ _

theorem split_card : Nat.card (C.Branches H i) = H.index :=
  Nat.card_congr (C.splitBranches H i).symm

def splitField (q : C.G ⧸ H) : (D i).F ≃ₐ[(D i).F] C.modelField H i a q :=
  C.baseBranch H i M q (C.split_fixed H i q)

def splitEmbedding (q : C.G ⧸ H) : subfield C H →+* (D i).F :=
  (C.splitField H i M q).symm.toRingEquiv.toRingHom.comp (C.branchEmbedding H i M q)

theorem splitEmbedding_base (q : C.G ⧸ H) (x : K) :
    C.splitEmbedding H i M q (algebraMap K (subfield C H) x) = (D i).square.loc x := by
  change (C.splitField H i M q).symm (C.branchEmbedding H i M q _) = _
  rw [C.branchEmbedding_base]
  exact (C.splitField H i M q).symm_apply_apply _

theorem splitEmbedding_val (q : C.G ⧸ H) (x : subfield C H) :
    algebraMap (D i).F E (C.splitEmbedding H i M q x) = C.modelEmbedding H i M q x :=
  congrArg Subtype.val ((C.splitField H i M q).apply_symm_apply (C.branchEmbedding H i M q x))

theorem splitEmbedding_injective : Function.Injective (C.splitEmbedding H i M) := by
  intro q r h
  apply C.modelEmbedding_injective H i M
  ext x
  rw [← C.splitEmbedding_val,← C.splitEmbedding_val,h]

end
end Ihara.Cover
