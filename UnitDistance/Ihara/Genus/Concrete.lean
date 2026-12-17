module

public import UnitDistance.Ihara.Genus.Frames

@[expose] public section

/-!
# Replacing the absolute local closure by the finite local model

The model is allowed to be larger than the field seen by the cover.
Evaluation still identifies the tuple spaces and preserves the pairing.
-/
namespace UnitDistance.Ihara.Genus
open _root_.Ihara _root_.Ihara.Tuples
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 3000
set_option maxRecDepth 2800

variable {O K Ω : Type} [CommRing O] [Field K] [Field Ω]
    [Algebra O K] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω]
    [IsSepClosed Ω] [IsGalois K Ω] [CharP Ω 2]
    {I : Type} {P : I → Type} [∀ i, Group (P i)]
    {D : ∀ i, PlaceData 2 K Ω (P i)} (C : Cover (PlaceData.places O D) 2)
    (H : Subgroup C.G) (i : I)
    {E : Type} [Field E] [Algebra (D i).F E] {a : P i ≃* Gal(E/(D i).F)}
    (M : PlaceData.Concrete (D i) a)

def action (a : P i ≃* Gal(E/(D i).F)) : Gal(E/(D i).F) →* C.G :=
  (C.f i).comp a.symm.toMonoidHom

def evaluate : C.tuples H i ≃ₗ[(D i).F] space (action C i a) (C.G ⧸ H) where
  toFun x := ⟨fun q => C.modelValue H i M q x, by
    intro g q
    obtain ⟨u,rfl⟩ := a.surjective g
    rw [C.modelValue_action]
    change _ = C.modelValue H i M (C.f i (a.symm (a u)) • q) x
    rw [a.symm_apply_apply]⟩
  invFun x := ⟨fun q => M.emb (x.val q), by
    intro σ q
    rw [← M.commute, x.property]
    change M.emb (x.val (C.f i (a.symm (a ((D i).e σ))) • q)) = _
    rw [a.symm_apply_apply]
    rfl⟩
  left_inv x := Subtype.ext (funext fun q => C.modelValue_emb H i M q x)
  right_inv x := by
    apply Subtype.ext
    funext q
    apply (show Function.Injective M.emb from M.emb.injective)
    exact C.modelValue_emb H i M q _
  map_add' x y := Subtype.ext (funext fun q => map_add (C.modelValue H i M q) x y)
  map_smul' c x := Subtype.ext (funext fun q => map_smul (C.modelValue H i M q) c x)

theorem evaluate_apply (x : C.tuples H i) (q : C.G ⧸ H) :
    (evaluate C H i M x).val q = C.modelValue H i M q x := rfl

theorem pair_transfer {F L T X : Type} [Field F] [Field L] [Field T] [Algebra F L]
    [Algebra F T] [Fintype X] (j : L →ₐ[F] T) {u v : X → L} {u' v' : X → T}
    {c : F} (hu : ∀ q, j (u q) = u' q) (hv : ∀ q, j (v q) = v' q)
    (h : ∑ q, u' q * v' q = algebraMap F T c) :
    ∑ q, u q * v q = algebraMap F L c := by
  apply (show Function.Injective j from j.injective)
  rw [map_sum,j.commutes]
  simp only [map_mul,hu,hv,h]

theorem evaluate_paired {J : Type} [Fintype J]
    {A B : (J → (D i).F) ≃ₗ[(D i).F] C.tuples H i} (h : Paired A B) :
    Paired (A.trans (evaluate C H i M)) (B.trans (evaluate C H i M)) := by
  intro x y
  exact pair_transfer M.emb (u:=fun q => C.modelValue H i M q (A x))
    (v:=fun q => C.modelValue H i M q (B y))
    (fun q => C.modelValue_emb H i M q (A x)) (fun q => C.modelValue_emb H i M q (B y)) (h x y)

end
end UnitDistance.Ihara.Genus
