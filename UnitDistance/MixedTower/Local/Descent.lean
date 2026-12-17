module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.PowerBasis

@[expose] public section

/-!
# Descent by a primitive element with invariant minimal polynomial
-/

noncomputable section
open Polynomial

namespace UnitDistance.MixedTower.Local

variable {K L E : Type} [Field K] [Field L] [Field E]
  [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]


private theorem lift_power_basis (P : PowerBasis L E) {T : Type} [Field T] (f : L →+* T)
    (t : T) (ht : (minpoly L P.gen).eval₂ f t = 0) :
    ∃ g : E →+* T, g P.gen = t ∧ ∀ x, g (algebraMap L E x) = f x := by
  let : Algebra L T := f.toAlgebra
  have h : aeval t (minpoly L P.gen) = 0 := ht
  exact ⟨(P.lift t h).toRingHom, P.lift_gen t h, (P.lift t h).commutes⟩


variable [IsGalois K L]

theorem restrict_range (K L E : Type) [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E] [IsGalois K L] :
    (AlgEquiv.restrictScalarsHom K : Gal(E/L) →* Gal(E/K)).range =
      (AlgEquiv.restrictNormalHom L : Gal(E/K) →* Gal(L/K)).ker := by
  apply le_antisymm
  · rintro _ ⟨σ,rfl⟩
    rw [MonoidHom.mem_ker]
    ext x
    apply (algebraMap L E).injective
    exact (((σ.restrictScalars K).restrictNormal_commutes L x).trans (σ.commutes x))
  · intro σ hσ
    rw [MonoidHom.mem_ker] at hσ
    have h (x : L) : σ (algebraMap L E x) = algebraMap L E x := by
      rw [← σ.restrictNormal_commutes L]
      exact congrArg (algebraMap L E) (DFunLike.congr_fun hσ x)
    exact ⟨{ σ.toRingEquiv with commutes' := h },rfl⟩

theorem galois_of_lift [FiniteDimensional K L] [FiniteDimensional K E]
    [FiniteDimensional L E] [IsGalois L E]
    (hs : Function.Surjective (AlgEquiv.restrictNormalHom L : Gal(E/K) →* Gal(L/K))) :
    IsGalois K E := by
  apply IsGalois.of_card_aut_eq_finrank
  let r := (AlgEquiv.restrictNormalHom L : Gal(E/K) →* Gal(L/K))
  rw [← r.ker.index_mul_card, Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective r hs,
    Subgroup.card_top, ← restrict_range,
    show Nat.card (AlgEquiv.restrictScalarsHom K : Gal(E/L) →* Gal(E/K)).range =
      Nat.card Gal(E/L) from Nat.card_congr
      (Equiv.ofInjective _ (AlgEquiv.restrictScalarsHom_injective K (S := L) (A := E))).symm,
    IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, Module.finrank_mul_finrank]

variable [FiniteDimensional K E]

theorem lift_of_minpoly_fixed (P : PowerBasis L E) (σ : Gal(L/K))
    (h : (minpoly L P.gen).map σ.toRingHom = minpoly L P.gen) :
    ∃ τ : Gal(E/K), AlgEquiv.restrictNormalHom L τ = σ ∧ τ P.gen = P.gen := by
  have he : (minpoly L P.gen).eval₂ ((algebraMap L E).comp σ.toRingHom) P.gen = 0 := by
    rw [← eval₂_map, h, ← aeval_def, minpoly.aeval]
  obtain ⟨f,hf,hc⟩ := lift_power_basis P _ P.gen he
  let g : E →ₐ[K] E := { f with
    commutes' := by
      intro x
      change f (algebraMap K E x) = algebraMap K E x
      rw [IsScalarTower.algebraMap_apply K L E, hc]
      exact congrArg (algebraMap L E) (σ.commutes x) }
  let τ : Gal(E/K) := AlgEquiv.ofBijective g ⟨g.injective,
    LinearMap.surjective_of_injective (show Function.Injective g.toLinearMap from g.injective)⟩
  refine ⟨τ,?_,hf⟩
  ext x
  apply (algebraMap L E).injective
  exact (τ.restrictNormal_commutes L x).trans (hc x)

omit [FiniteDimensional K E] in
theorem power_lift (P : PowerBasis L E) {σ : Gal(L/K)} {τ : Gal(E/K)}
    (hσ : AlgEquiv.restrictNormalHom L τ = σ) (hτ : τ P.gen = P.gen) {n : ℕ}
    (hn : σ^n = 1) : τ^n = 1 := by
  have h : τ^n ∈ (AlgEquiv.restrictScalarsHom K : Gal(E/L) →* Gal(E/K)).range := by
    rw [restrict_range, MonoidHom.mem_ker, map_pow, hσ, hn]
  obtain ⟨γ,hγ⟩ := h
  have hm : (τ^n) P.gen = P.gen := by
    rw [AlgEquiv.coe_pow]
    exact Function.iterate_fixed hτ _
  rw [← hγ] at hm ⊢
  have he : γ.toAlgHom = AlgHom.id L E := P.algHom_ext hm
  have hg : γ = 1 := by ext x; exact DFunLike.congr_fun he x
  rw [hg,map_one]

theorem galois_of_minpoly_fixed [FiniteDimensional K L] [FiniteDimensional L E]
    [IsGalois L E] (P : PowerBasis L E)
    (h : ∀ σ : Gal(L/K), (minpoly L P.gen).map σ.toRingHom = minpoly L P.gen) :
    IsGalois K E := by
  apply galois_of_lift (L := L)
  intro σ
  obtain ⟨τ,hτ,_⟩ := lift_of_minpoly_fixed P σ (h σ)
  exact ⟨τ,hτ⟩

end UnitDistance.MixedTower.Local

