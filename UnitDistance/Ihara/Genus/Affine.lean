module

public import UnitDistance.Ihara.NormalizationMap
public import UnitDistance.Ihara.Sites.Basic
public import UnitDistance.Ihara.Genus.Frames

@[expose] public section

/-!
# The affine order in the separable closure and in the cover field

Integrality over the seed normalization and over the new polynomial
chart agree on the cover. The proof compares the two integral scalar
extensions of the polynomial chart in the seed field.
-/
namespace UnitDistance.Ihara.Genus
open _root_.Ihara _root_.Ihara.asClosure Curve
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 3000

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra F K] [Algebra F Ω] [Algebra K Ω]
    (t : K) [Algebra (normalization {t}) Ω]

theorem integral_lift {A B R L : Type} [CommRing A] [CommRing B] [CommRing R] [Field L]
    [Algebra A R] [Algebra R L] [Algebra B L] [Algebra.IsIntegral A R]
    (e : A ≃+* B) (h : (algebraMap B L).comp e.toRingHom =
      (algebraMap R L).comp (algebraMap A R)) (x : L) :
    IsIntegral R x ↔ IsIntegral B x := by
  let _ : Algebra A L := ((algebraMap R L).comp (algebraMap A R)).toAlgebra
  let _ : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [← e.isIntegral_iff h]
  exact ⟨fun hx => isIntegral_trans x hx, fun hx => hx.tower_top⟩

theorem integral_affine (he : ∀ a : normalization {t},
    algebraMap (normalization {t}) Ω a = algebraMap K Ω a.val) (x : Ω) :
    IsIntegral (normalization {t}) x ↔ x ∈ Curve.affine (algebraMap K Ω t) := by
  let A := Algebra.adjoin F ({t} : Set K)
  let f := overF (algebraMap K Ω)
  let _ : Algebra A (normalization {t}) :=
    inferInstanceAs (Algebra A (integralClosure A K))
  let _ : Algebra.IsIntegral A (normalization {t}) :=
    inferInstanceAs (Algebra.IsIntegral A (integralClosure A K))
  have hb : Algebra.adjoin F ({algebraMap K Ω t} : Set Ω) = A.map f := by
    rw [show ({algebraMap K Ω t} : Set Ω) = f '' {t} from (Set.image_singleton (f:=f)).symm,
      Algebra.adjoin_image]
  have hu (B : Subalgebra F Ω) (hB : B = A.map f) :
      IsIntegral (normalization {t}) x ↔ IsIntegral B x := by
    subst B
    refine integral_lift (A.equivMapOfInjective f f.injective).toRingEquiv ?_ x
    ext a
    exact (he (algebraMap A (normalization {t}) a)).symm
  exact hu _ hb

end

open Sites Six
variable {S : Type} {f : S → ℕ} {n g₀ : ℕ} (s : SeedData S f n g₀)
    (M : ∀ i, Model (s.R i)) (C : Cover (places s M) 2)
    (H : Subgroup C.G)

abbrev parameter := algebraMap s.K (subfield C H) s.t

theorem affine_test (x : subfield C H) :
    x.val ∈ C.lattice H ↔ x ∈ Curve.affine (parameter s M C H) := by
  rw [C.lattice_iff,and_iff_right x.property,integral_affine s.t (Ω:=Ω s) (fun _ => rfl)]
  exact affine_map_iff (overF (subfield C H).val.toRingHom) (parameter s M C H)

def affineEquiv : C.lattice H ≃ₗ[F] Curve.affine (parameter s M C H) :=
  LinearEquiv.ofBijective
    (AddMonoidHom.toZModLinearMap 2 (show C.lattice H →+ Curve.affine (parameter s M C H) from
      { toFun x := ⟨inField C H x,(affine_test s M C H _).mp x.property⟩
        map_zero' := rfl
        map_add' _ _ := rfl }))
    ⟨fun _ _ h => Subtype.ext (congrArg (fun x : Curve.affine (parameter s M C H) => x.val.val) h),
      fun x => ⟨⟨x.val.val,(affine_test s M C H x.val).mpr x.property⟩,rfl⟩⟩

theorem affineEquiv_val (x : C.lattice H) :
    (affineEquiv s M C H x).val = inField C H x := rfl

end
end UnitDistance.Ihara.Genus
