module

public import Ihara.Conjugates
public import Ihara.Places

@[expose] public section

/-!
# Conjugate embeddings at each place

For an intermediate field attached to H, the local action on its embeddings
is the prescribed action on left cosets. On a prime step the stabilizer of
a coset translates the affine primitive by the conjugated character.
-/

namespace Ihara.Cover
noncomputable section
set_option autoImplicit false

open asClosure

variable {p : ℕ} {O K Ω : Type} [CommRing O] [Field K] [Field Ω]
    [Algebra O K] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω]
    [Fact p.Prime] [CharP Ω p] [IsSepClosed Ω] [IsGalois K Ω]
    {I : Type} {P : I → Type} [∀ i, Group (P i)]
    {D : ∀ i, PlaceData p K Ω (P i)} (C : Cover (PlaceData.places O D) p)
    (H : Subgroup C.G) (i : I)

def embedding (q : C.G ⧸ H) : subfield C H →+* (D i).Ψ :=
  (D i).square.j.comp (C.conjugate H q).toRingHom

theorem embedding_mk (g : C.G) (z : subfield C H) :
    C.embedding H i (QuotientGroup.mk g) z = (D i).square.j (C.representative g z.val) :=
  congrArg (D i).square.j (C.conjugate_mk H g z)

theorem embedding_injective : Function.Injective (C.embedding H i) := by
  intro q r h
  exact C.conjugate_injective H (AlgHom.ext fun z => (D i).square.j.injective
    (DFunLike.congr_fun h z))

theorem embedding_base (q : C.G ⧸ H) (a : K) :
    C.embedding H i q (algebraMap K (subfield C H) a) =
      algebraMap (D i).F (D i).Ψ ((D i).square.loc a) := by
  change (D i).square.j (C.conjugate H q (algebraMap K (subfield C H) a)) = _
  rw [AlgHom.commutes,(D i).square.ext]

theorem local_action (σ : Gal((D i).Ψ/(D i).F)) :
    C.actionMap ((D i).square.restrict σ) = C.f i ((D i).e σ) :=
  (C.agrees i σ).symm

theorem equivariant (σ : Gal((D i).Ψ/(D i).F)) (q : C.G ⧸ H) (z : subfield C H) :
    σ (C.embedding H i q z) = C.embedding H i (C.f i ((D i).e σ) • q) z := by
  change σ ((D i).square.j (C.conjugate H q z)) =
    (D i).square.j (C.conjugate H (C.f i ((D i).e σ) • q) z)
  rw [← (D i).square.commute,← C.local_action,C.conjugate_smul]

/-- Every embedding at a marked split place has image in the completion. -/
theorem split_image [Subsingleton (P i)] (q : C.G ⧸ H) (z : subfield C H) :
    ∃ x : (D i).F, algebraMap (D i).F (D i).Ψ x = C.embedding H i q z := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  rw [C.equivariant,Subsingleton.elim ((D i).e σ) 1,map_one,one_smul]

theorem stabilizes_iff (g : C.G) (u : P i) :
    C.f i u • (QuotientGroup.mk g : C.G ⧸ H) = QuotientGroup.mk g ↔
      g⁻¹ * C.f i u * g ∈ H := by
  rw [eq_comm,MulAction.Quotient.smul_mk,QuotientGroup.eq,smul_eq_mul,← mul_assoc]

theorem conjugated_action (g : C.G) (σ : Gal((D i).Ψ/(D i).F)) :
    C.actionMap ((C.representative g)⁻¹ * (D i).square.restrict σ * C.representative g) =
      g⁻¹ * C.f i ((D i).e σ) * g := by
  rw [map_mul,map_mul,map_inv,C.represents,C.local_action]

variable {C H} {χ : H →* Multiplicative (ZMod p)} {z : Ω}

theorem Primitive.local_translation (hz : C.Primitive H χ z) (g : C.G)
    (σ : Gal((D i).Ψ/(D i).F)) (h : g⁻¹ * C.f i ((D i).e σ) * g ∈ H) :
    σ ((D i).square.j (C.representative g z)) - (D i).square.j (C.representative g z) =
      ZMod.castHom (m := p) dvd_rfl (D i).Ψ
        (χ ⟨g⁻¹ * C.f i ((D i).e σ) * g,h⟩).toAdd := by
  let s := C.representative g
  let τ := s⁻¹ * (D i).square.restrict σ * s
  have ht : C.actionMap τ = g⁻¹ * C.f i ((D i).e σ) * g := C.conjugated_action i g σ
  have hm : C.actionMap τ ∈ H := ht.symm ▸ h
  have he := hz.action τ hm
  rw [show (⟨C.actionMap τ,hm⟩ : H) = ⟨g⁻¹ * C.f i ((D i).e σ) * g,h⟩ from
    Subtype.ext ht] at he
  have ha : s (τ z) = (D i).square.restrict σ (s z) := by
    change (s * (s⁻¹ * (D i).square.restrict σ * s)) z = _
    rw [← mul_assoc s,mul_inv_cancel_left]
    rfl
  change σ ((D i).square.j (s z)) - (D i).square.j (s z) = _
  rw [← (D i).square.commute,← ha,← map_sub,← map_sub,he]
  obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective (χ ⟨g⁻¹ * C.f i ((D i).e σ) * g,h⟩).toAdd
  rw [← hn,map_natCast,map_natCast,map_natCast,map_natCast]

end
end Ihara.Cover
