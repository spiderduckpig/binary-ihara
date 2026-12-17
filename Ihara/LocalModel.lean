module

public import Ihara.LocalCharacter

@[expose] public section

/-!
# The absolute local quotient attached to a concrete finite extension

A finite Galois model E over F with a specified group isomorphism gives
the local data at any embedding of K into F. Its action is identified
with the action on the fixed field of the local kernel.
-/

namespace Ihara
noncomputable section
set_option autoImplicit false
open Module Filter Topology

namespace LocalModel

variable {F E Ψ P : Type} [Field F] [Field E] [Field Ψ] [Group P]
    [Algebra F E] [Algebra F Ψ] [IsGalois F Ψ] [IsGalois F E]
    (ι : E →ₐ[F] Ψ) (a : P ≃* Gal(E/F))

def quotient : Gal(Ψ/F) →* P :=
  let _ : Algebra E Ψ := ι.toAlgebra
  let _ : IsScalarTower F E Ψ := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  a.symm.toMonoidHom.comp (AlgEquiv.restrictNormalHom E)

theorem quotient_onto : Function.Surjective (quotient ι a) := by
  let _ : Algebra E Ψ := ι.toAlgebra
  let _ : IsScalarTower F E Ψ := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  exact a.symm.surjective.comp (AlgEquiv.restrictNormalHom_surjective Ψ)

omit [IsGalois F Ψ] in
theorem quotient_action (σ : Gal(Ψ/F)) (x : E) :
    ι (a (quotient ι a σ) x) = σ (ι x) := by
  let _ : Algebra E Ψ := ι.toAlgebra
  let _ : IsScalarTower F E Ψ := IsScalarTower.of_algebraMap_eq fun y => (ι.commutes y).symm
  change ι (a (a.symm (AlgEquiv.restrictNormalHom E σ)) x) = _
  rw [a.apply_symm_apply]
  exact AlgEquiv.restrictNormal_commutes σ E x

theorem quotient_lc [FiniteDimensional F E] : IsLocallyConstant (quotient ι a) := by
  let b := finBasis F E
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have h : ∀ᶠ τ : Gal(Ψ/F) in 𝓝 σ, ∀ i, τ (ι (b i)) = σ (ι (b i)) :=
    Filter.eventually_all.mpr fun i => (asClosure.galois_smooth F Ψ _).eventually_eq _
  refine h.mono fun τ hτ => a.injective ?_
  have he : (a (quotient ι a τ)).toLinearMap = (a (quotient ι a σ)).toLinearMap := by
    apply b.ext
    intro i
    apply ι.injective
    exact (quotient_action ι a τ _).trans ((hτ i).trans (quotient_action ι a σ _).symm)
  exact AlgEquiv.ext fun x => DFunLike.congr_fun he x

end LocalModel

namespace PlaceData

variable {p : ℕ} [Fact p.Prime] {K Ω P : Type} [Field K] [Field Ω]
    [Algebra K Ω] [Group P] (D : PlaceData p K Ω P)
    {E : Type} [Field E]

structure Concrete [Algebra D.F E] (a : P ≃* Gal(E/D.F)) where
  iso : E ≃ₐ[D.F] D.realization
  action : ∀ (u : P) (x : E), iso (a u x) = D.localAut u (iso x)

section
variable [Algebra D.F E] [FiniteDimensional D.F E] [IsGalois D.F E]
    (a : P ≃* Gal(E/D.F)) (ι : E →ₐ[D.F] D.Ψ)
    (h : ∀ σ x, ι (a (D.e σ) x) = σ (ι x))

include h in
omit [FiniteDimensional D.F E] [IsGalois D.F E] in
theorem fixed_image (x : E) : ι x ∈ D.realization := by
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  intro σ hσ
  rw [← h,MonoidHom.mem_ker.mp hσ,map_one]
  rfl

def identify (h : ∀ σ x, ι (a (D.e σ) x) = σ (ι x)) : Concrete D a := by
  let f : E →ₐ[D.F] D.realization := ι.codRestrict _ (fixed_image D a ι h)
  have := D.finite_realization
  have he : finrank D.F E = finrank D.F D.realization := by
    rw [D.realization_degree,← IsGalois.card_aut_eq_finrank]
    exact Nat.card_congr a.symm.toEquiv
  have hf : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) he).mp f.injective
  refine ⟨AlgEquiv.ofBijective f ⟨f.injective,hf⟩,?_⟩
  intro u x
  obtain ⟨σ,rfl⟩ := D.onto u
  apply Subtype.ext
  rw [D.localAut_apply]
  exact h σ x
end

section
variable (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    {F : Type} [Field F] [CharP F p] [Module (ZMod p) F]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (loc : K →+* F) (r : Regular p F) (a : P ≃* Gal(E/F))

abbrev ofFinite : PlaceData p K Ω P where
  F := F
  Ψ := SeparableClosure F
  square := Square.extend loc
  regular := r
  e := LocalModel.quotient IsSepClosed.lift a
  onto := LocalModel.quotient_onto _ _
  lc := LocalModel.quotient_lc _ _

def concrete : Concrete (ofFinite p Ω loc r a) a :=
  identify (ofFinite p Ω loc r a) a (IsSepClosed.lift : E →ₐ[F] SeparableClosure F)
    (LocalModel.quotient_action (IsSepClosed.lift : E →ₐ[F] SeparableClosure F) a)
end

end PlaceData
end
end Ihara
