module

public import Ihara.Absolute

@[expose] public section

/-!
# Localization of Artin–Schreier characters

A commuting square of field embeddings induces a continuous restriction
between the two Galois groups. With the global side passed to the affine
quotient this still identifies the scalar characters on the same right side.
-/

namespace Ihara
noncomputable section
set_option autoImplicit false

variable {K Ω F Ψ : Type} [Field K] [Field Ω] [Field F] [Field Ψ]
    [Algebra K Ω] [Algebra F Ψ] [IsGalois K Ω] [IsGalois F Ψ]

structure Square (K Ω F Ψ : Type) [Field K] [Field Ω] [Field F] [Field Ψ]
    [Algebra K Ω] [Algebra F Ψ] where
  loc : K →+* F
  j : Ω →+* Ψ
  ext : ∀ a, j (algebraMap K Ω a) = algebraMap F Ψ (loc a)

namespace Square

/-- A choice of a place above the given embedding. -/
def extend [IsSepClosed Ψ] (loc : K →+* F) : Square K Ω F Ψ := by
  letI : Algebra K Ψ := ((algebraMap F Ψ).comp loc).toAlgebra
  let j : Ω →ₐ[K] Ψ := IsSepClosed.lift
  exact ⟨loc,j.toRingHom,j.commutes⟩

variable (s : Square K Ω F Ψ)

theorem exists_restriction :
    ∃ r : Gal(Ψ/F) →* Gal(Ω/K), ∀ σ z, s.j (r σ z) = σ (s.j z) := by
  letI : Algebra K F := s.loc.toAlgebra
  letI : Algebra K Ψ := ((algebraMap F Ψ).comp s.loc).toAlgebra
  letI : Algebra Ω Ψ := s.j.toAlgebra
  haveI : IsScalarTower K F Ψ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower K Ω Ψ := IsScalarTower.of_algebraMap_eq fun a => (s.ext a).symm
  exact ⟨(AlgEquiv.restrictNormalHom Ω).comp (AlgEquiv.restrictScalarsHom K),
    fun σ z => AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) Ω z⟩

def restrict : Gal(Ψ/F) →* Gal(Ω/K) := s.exists_restriction.choose

theorem commute (σ : Gal(Ψ/F)) (z : Ω) : s.j (s.restrict σ z) = σ (s.j z) :=
  s.exists_restriction.choose_spec σ z

theorem continuous : Continuous s.restrict := by
  letI : TopologicalSpace Ψ := ⊥
  haveI : DiscreteTopology Ψ := ⟨rfl⟩
  let f (g : Gal(Ω/K)) (a : Ω) := s.j (g a)
  have hf : Continuous f :=
    continuous_pi fun a => ((asClosure.galois_smooth K Ω a).comp s.j).continuous
  have hi : Function.Injective f :=
    fun _ _ he => AlgEquiv.ext fun a => s.j.injective (congrFun he a)
  apply (hf.isClosedEmbedding hi).isEmbedding.isInducing.continuous_iff.mpr
  apply continuous_pi
  intro z
  have he : (fun σ => (f ∘ s.restrict) σ z) = fun σ : Gal(Ψ/F) => σ (s.j z) :=
    funext fun σ => s.commute σ z
  rw [he]
  exact (asClosure.galois_smooth F Ψ (s.j z)).continuous

variable (p : ℕ) (O : Type) [CommRing O] [Algebra O K] [Algebra O Ω] [IsScalarTower O K Ω]
    [Fact p.Prime] [CharP Ω p] [IsSepClosed Ω]

open asClosure

def toAffine : Gal(Ψ/F) →* GroupOfCover p O K Ω :=
  (absolute p O K Ω).quotient.comp s.restrict

theorem continuous_toAffine : Continuous (s.toAffine p O) :=
  (absolute p O K Ω).quotient_continuous.comp s.continuous

variable [Module (ZMod p) O] [Module (ZMod p) F]

def onBase : O →ₗ[ZMod p] F :=
  (s.loc.comp (algebraMap O K)).toAddMonoidHom.toZModLinearMap p

variable [CharP O p] [CharP F p] [IsDomain O] [IsIntegrallyClosed O] [IsFractionRing O K]

theorem onBase_wp (a : O) :
    s.onBase p O ((model p O K Ω).L a) = Absolute.wp p F (s.onBase p O a) := by
  change s.loc (algebraMap O K (a^p-a)) = s.loc (algebraMap O K a)^p - s.loc (algebraMap O K a)
  rw [map_sub,map_pow,map_sub,map_pow]

variable [CharP Ψ p] [IsSepClosed Ψ]

theorem compatible (a : O) (x : Gal(Ψ/F)) :
    ((model p O K Ω).character a).val (s.toAffine p O x) =
    ((Absolute.model p F Ψ).character (s.onBase p O a)).val x := by
  let j : asClosure p O Ω →+* Ψ := s.j.comp (asClosure p O Ω).val.toRingHom
  refine (model p O K Ω).restrict_character (Absolute.model p F Ψ)
    (s.toAffine p O) (s.onBase p O) j.toAddMonoidHom ?_ ?_ ?_ ?_ a x
  · intro b
    change s.j (algebraMap O Ω b) = algebraMap F Ψ (s.loc (algebraMap O K b))
    rw [IsScalarTower.algebraMap_apply O K Ω,s.ext]
  · intro z
    change s.j (z.val^p-z.val) = (s.j z.val)^p - s.j z.val
    rw [map_sub,map_pow]
  · exact fun g z => s.commute g z.val
  · intro b
    obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective b
    simp only [map_natCast]
    exact map_natCast j n

end Square
end
end Ihara
