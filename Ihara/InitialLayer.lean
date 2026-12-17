module

public import Ihara.ModelTuples

@[expose] public section

/-!
# The initial field and the initial lattice

At the whole subgroup the affine lattice is the integrally closed base
ring. There is one local tuple coordinate, valued in the completion.
Under both identifications the diagonal map is the original localization.
-/

namespace Ihara.Cover
noncomputable section
set_option autoImplicit false
open asClosure

variable {O K Ω : Type} [CommRing O] [Field K] [Field Ω]
    [Algebra O K] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω]
    [IsSepClosed Ω] [IsGalois K Ω]
    {I : Type} {P : I → Type} [∀ i, Group (P i)]
variable {p : ℕ} [Fact p.Prime] [CharP Ω p]
    {D : ∀ i, PlaceData p K Ω (P i)} (C : Cover (PlaceData.places O D) p)
    (H : Subgroup C.G) (i : I)

theorem diagonal_base (x : K) :
    C.diagonal H i (algebraMap K (subfield C H) x) =
      algebraMap (D i).F (C.tuples H i) ((D i).square.loc x) :=
  Subtype.ext (funext fun q => C.embedding_base H i q x)

theorem base_surj : Function.Surjective (algebraMap K (subfield C ⊤)) := by
  intro x
  have he : ∀ σ : Gal(Ω/K), σ x.val = x.val :=
    fun σ => (C.fixed_iff ⊤ x.val).mp x.property σ trivial
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x.val).mpr he
  exact ⟨a,Subtype.ext ha⟩

def firstField : K ≃ₐ[K] subfield C ⊤ :=
  AlgEquiv.ofBijective (Algebra.ofId K _) ⟨(algebraMap K (subfield C ⊤)).injective,C.base_surj⟩

theorem firstField_val (x : K) : (C.firstField x).val = algebraMap K Ω x := rfl

theorem firstTuples_surj : Function.Surjective (algebraMap (D i).F (C.tuples ⊤ i)) := by
  intro t
  have : Subsingleton (C.G ⧸ (⊤ : Subgroup C.G)) := QuotientGroup.subsingleton_quotient_top
  let q : C.G ⧸ (⊤ : Subgroup C.G) := QuotientGroup.mk 1
  have h (σ : Gal((D i).Ψ/(D i).F)) : σ (t.val q) = t.val q := by
    rw [t.property,Subsingleton.elim (C.localMap i σ • q) q]
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (t.val q)).mpr h
  refine ⟨a,Subtype.ext (funext fun y => ?_)⟩
  change algebraMap (D i).F (D i).Ψ a = t.val y
  rw [ha,Subsingleton.elim y q]

def firstTuples : (D i).F ≃ₐ[(D i).F] C.tuples ⊤ i :=
  AlgEquiv.ofBijective (Algebra.ofId (D i).F _)
    ⟨fun _ _ h => (algebraMap (D i).F (D i).Ψ).injective
      (congrFun (congrArg Subtype.val h) (QuotientGroup.mk 1)),C.firstTuples_surj i⟩

theorem firstTuples_apply (x : (D i).F) (q : C.G ⧸ (⊤ : Subgroup C.G)) :
    (C.firstTuples i x).val q = algebraMap (D i).F (D i).Ψ x := rfl

theorem firstTuples_model {E : Type} [Field E] [Algebra (D i).F E]
    {a : P i ≃* Gal(E/(D i).F)} (M : PlaceData.Concrete (D i) a) (x : (D i).F)
    (q : C.G ⧸ (⊤ : Subgroup C.G)) :
    C.modelValue ⊤ i M q (C.firstTuples i x) = algebraMap (D i).F E x :=
  (C.modelValue ⊤ i M q).commutes x

theorem firstField_diagonal (x : K) :
    C.diagonal ⊤ i (C.firstField x) = C.firstTuples i ((D i).square.loc x) :=
  C.diagonal_base ⊤ i x

variable [Module (ZMod p) Ω] [Module (ZMod p) O]

def latticeMap : O →ₗ[ZMod p] C.lattice ⊤ :=
  AddMonoidHom.toZModLinearMap p
    { toFun x := ⟨algebraMap O Ω x,(C.lattice_iff ⊤ _).mpr ⟨by
        rw [IsScalarTower.algebraMap_apply O K Ω]
        exact (subfield C ⊤).algebraMap_mem _,isIntegral_algebraMap⟩⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' x y := Subtype.ext (map_add _ x y) }

variable [IsIntegrallyClosed O] [IsFractionRing O K]

theorem latticeMap_bijective : Function.Bijective C.latticeMap := by
  constructor
  · intro a b h
    have he : algebraMap O Ω a = algebraMap O Ω b := congrArg Subtype.val h
    rw [IsScalarTower.algebraMap_apply O K Ω,IsScalarTower.algebraMap_apply O K Ω] at he
    exact IsFractionRing.injective O K ((algebraMap K Ω).injective he)
  · intro z
    obtain ⟨hz,hi⟩ := (C.lattice_iff ⊤ _).mp z.property
    obtain ⟨x,hx⟩ := C.base_surj ⟨z.val,hz⟩
    have he : algebraMap K Ω x = z.val := congrArg Subtype.val hx
    have hi' : IsIntegral O (algebraMap K Ω x) := he.symm ▸ hi
    obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (isIntegral_algebraMap_iff.mp hi' : IsIntegral O x)
    refine ⟨y,Subtype.ext ?_⟩
    change algebraMap O Ω y = z.val
    rw [IsScalarTower.algebraMap_apply O K Ω,hy,he]

def firstLattice : O ≃ₗ[ZMod p] C.lattice ⊤ :=
  LinearEquiv.ofBijective C.latticeMap C.latticeMap_bijective

theorem firstLattice_val (x : O) : (C.firstLattice x).val = algebraMap O Ω x := rfl

theorem firstLattice_diagonal (x : O) :
    C.diagonal ⊤ i ⟨(C.firstLattice x).val,((C.lattice_iff ⊤ _).mp
      (C.firstLattice x).property).1⟩ = C.firstTuples i ((D i).square.loc (algebraMap O K x)) := by
  rw [← C.firstField_diagonal]
  apply congrArg
  apply Subtype.ext
  rw [C.firstLattice_val,C.firstField_val,IsScalarTower.algebraMap_apply O K Ω]

end
end Ihara.Cover
