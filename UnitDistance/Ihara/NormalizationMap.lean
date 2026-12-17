module

public import UnitDistance.Ihara.ChartValues

@[expose] public section

/-!
# Normalization commutes with changing the ambient field on old elements

Transport a chart by a field embedding. The generated coefficient rings
map onto one another. Integrality can therefore be read on either side.
-/
namespace UnitDistance.Ihara.Curve
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
  (f : K →ₐ[F] L) {x : K}

theorem integral_map_iff (R : Subalgebra F K) :
    IsIntegral (R.map f) (f x) ↔ IsIntegral R x := by
  let S := R.map f
  let g := f.toRingHom.comp (algebraMap R K)
  letI : Algebra R L := g.toAlgebra
  let e : K →ₐ[R] L := { f.toRingHom with commutes' := fun _ => rfl }
  let s : R →+* S := g.codRestrict S.toSubring (fun a => ⟨a.val,a.property,rfl⟩)
  letI : Algebra R S := s.toAlgebra
  letI : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hs : Function.Surjective (algebraMap R S) := by
    rintro ⟨_,a,ha,rfl⟩
    exact ⟨⟨a,ha⟩,rfl⟩
  letI := Algebra.isIntegral_of_surjective hs
  have hu : IsIntegral R (f x) ↔ IsIntegral R x := isIntegral_algHom_iff e f.injective
  exact ⟨fun h => hu.mp (isIntegral_trans _ h),fun h => (hu.mpr h).tower_top⟩

theorem normalization_image_iff (s : Set K) :
    f x ∈ normalization (f '' s) ↔ x ∈ normalization s := by
  change IsIntegral (Algebra.adjoin F (f '' s)) (f x) ↔ IsIntegral (Algebra.adjoin F s) x
  rw [Algebra.adjoin_image]
  exact integral_map_iff f _

theorem affine_map_iff (t : K) : f x ∈ affine (f t) ↔ x ∈ affine t := by
  have h := normalization_image_iff (x:=x) f {t}
  rw [Set.image_singleton] at h
  exact h

theorem other_map_iff (t : K) : f x ∈ other (f t) ↔ x ∈ other t := by
  have h := affine_map_iff (x:=x) f t⁻¹
  rw [map_inv₀] at h
  exact h

theorem overlap_map_iff (t : K) : f x ∈ overlap (f t) ↔ x ∈ overlap t := by
  have h := normalization_image_iff (x:=x) f {t,t⁻¹}
  rw [Set.image_insert_eq,Set.image_singleton,map_inv₀] at h
  exact h

end
end UnitDistance.Ihara.Curve
