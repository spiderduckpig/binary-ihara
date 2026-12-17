module

public import Ihara.FiniteModel
public import Mathlib.Algebra.CharP.IntermediateField

@[expose] public section

/-!
# The stabilizer character of a branch

Conjugation by the inverse of the chosen coset representative takes
the local stabilizer into H. Restriction of the layer character along
this map measures translation of the local primitive.
-/

namespace Ihara.Cover
noncomputable section
set_option autoImplicit false

variable {O K Ω : Type} [CommRing O] [Field K] [Field Ω]
    [Algebra O K] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω]
    [IsSepClosed Ω] [IsGalois K Ω]
    {I : Type} {P : I → Type} [∀ i, Group (P i)]
variable {p : ℕ} [Fact p.Prime] [CharP Ω p]
    {D : ∀ i, PlaceData p K Ω (P i)} (C : Cover (PlaceData.places O D) p)
    (H : Subgroup C.G) (χ : H →* Multiplicative (ZMod p)) (i : I)

theorem conjugate_mem (q : C.G ⧸ H) (u : C.localStab H i q) :
    q.out⁻¹ * C.f i u.val * q.out ∈ H := by
  rw [← C.localStab_mk,QuotientGroup.out_eq']
  exact u.property

def localConjugate (q : C.G ⧸ H) : C.localStab H i q →* H where
  toFun u := ⟨q.out⁻¹ * C.f i u.val * q.out,C.conjugate_mem H i q u⟩
  map_one' := Subtype.ext (by
    change q.out⁻¹ * C.f i 1 * q.out = 1
    rw [map_one,mul_one,inv_mul_cancel])
  map_mul' u v := Subtype.ext (by
    change q.out⁻¹ * C.f i (u.val*v.val) * q.out =
      q.out⁻¹ * C.f i u.val * q.out * (q.out⁻¹ * C.f i v.val * q.out)
    simp only [map_mul,mul_assoc,mul_inv_cancel_left])

def localChar (q : C.G ⧸ H) : C.localStab H i q →* Multiplicative (ZMod p) :=
  χ.comp (C.localConjugate H i q)

def liftPoint (q : C.G ⧸ H) : C.G ⧸ nextSubgroup H χ := QuotientGroup.mk q.out

theorem project_liftPoint (q : C.G ⧸ H) :
    Cosets.project (next_le H χ) (C.liftPoint H χ q) = q := QuotientGroup.out_eq' q

theorem fixes_liftPoint (q : C.G ⧸ H) (u : C.localStab H i q) :
    C.f i u.val • C.liftPoint H χ q = C.liftPoint H χ q ↔ C.localChar H χ i q u = 1 :=
  (C.stabilizes_iff _ i _ _).trans (next_mem H χ _ (C.conjugate_mem H i q u))

def ramifies {Q : Type} [Group Q] (α : P i →* Q) (q : C.G ⧸ H) : Prop :=
  ∃ u : C.localStab H i q, u.val ∈ α.ker ∧ C.localChar H χ i q u ≠ 1

namespace Primitive

variable {C H χ} {z : Ω} (hz : C.Primitive H χ z)

def localRoot (hz : C.Primitive H χ z) (q : C.G ⧸ H) : (D i).realization :=
  let a := C.diagonal (nextSubgroup H χ) i ⟨z,hz.mem⟩
  ⟨a.val (C.liftPoint H χ q),C.tuple_fixed _ i a _⟩

theorem localRoot_val (q : C.G ⧸ H) :
    (hz.localRoot i q).val = (D i).square.j (C.representative q.out z) :=
  C.diagonal_mk _ i ⟨z,hz.mem⟩ q.out

theorem localRoot_action (q : C.G ⧸ H) (u : C.localStab H i q) :
    (D i).localAut u.val (hz.localRoot i q) - hz.localRoot i q =
      ZMod.castHom (m := p) dvd_rfl (D i).realization (C.localChar H χ i q u).toAdd := by
  obtain ⟨u,hu⟩ := u
  obtain ⟨σ,rfl⟩ := (D i).onto u
  apply Subtype.ext
  change ((D i).localAut ((D i).e σ) (hz.localRoot i q)).val - (hz.localRoot i q).val = _
  rw [(D i).localAut_apply,hz.localRoot_val,
    hz.local_translation i q.out σ (C.conjugate_mem H i q ⟨(D i).e σ,hu⟩)]
  let t := (C.localChar H χ i q ⟨(D i).e σ,hu⟩).toAdd
  change ZMod.castHom (m := p) dvd_rfl (D i).Ψ t =
    (D i).realization.val (ZMod.castHom (m := p) dvd_rfl (D i).realization t)
  obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective t
  rw [← hn,map_natCast,map_natCast,map_natCast]

end Primitive
end
end Ihara.Cover
