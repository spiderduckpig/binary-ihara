module

public import UnitDistance.Ihara.PrincipalCech
public import UnitDistance.Ihara.SeriesField
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

/-!
# Valuations and the two normalized charts

The intersection of the charts consists of elements algebraic over the
constant field. This proves finiteness of the kernel in every layer that
has a rational point. Finiteness of the cokernel is a separate issue.
-/
namespace UnitDistance.Ihara.Curve
open Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] [Algebra F K]

theorem coordinate_mem {s : Set K} {z : K} (h : z ∈ s) : z ∈ normalization s :=
  (integralClosure (Algebra.adjoin F s) K).algebraMap_mem ⟨z,Algebra.subset_adjoin h⟩

theorem bound_adjoin {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (ν : Valuation K Γ) {s : Set K} (h : ∀ z ∈ s, ν z ≤ 1) :
    ∀ z ∈ Algebra.adjoin F s, ν z ≤ 1 := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem y hy => exact h y hy
  | algebraMap a => exact Series.bit_le_one ν a
  | add x y _ _ hx hy => exact ν.map_add_le hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_le_one₀ hx zero_le hy

theorem bound_normalization {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (ν : Valuation K Γ) {s : Set K} (h : ∀ z ∈ s, ν z ≤ 1) {y : K}
    (hy : y ∈ normalization s) : ν y ≤ 1 := by
  exact Chart.local_le_one (R:=Algebra.adjoin F s) ν
    (fun r => bound_adjoin ν h r.val r.property) hy

theorem normalization_iff_values {s : Set K} {y : K} :
    y ∈ normalization s ↔ ∀ V : ValuationSubring K, (∀ z ∈ s, z ∈ V) → y ∈ V := by
  constructor
  · intro h V hv
    exact (V.valuation_le_one_iff _).mp (bound_normalization V.valuation
      (fun z hz => (V.valuation_le_one_iff _).mpr (hv z hz)) h)
  · intro h
    by_contra hn
    change y ∉ (integralClosure (Algebra.adjoin F s) K).toSubring at hn
    obtain ⟨V,hV,he⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
    exact he (h V fun _ hz => hV (coordinate_mem hz))

theorem reciprocal_criterion {x y : K} (hy : y ∈ overlap x)
    (h : ∀ V : ValuationSubring K, x ∉ V → y ∈ V) : y ∈ other x := by
  apply normalization_iff_values.mpr
  intro V hv
  by_cases hx : x ∈ V
  · exact normalization_iff_values.mp hy V (by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl|hz
      · exact hx
      · exact hv _ hz)
  · exact h V hx

theorem intersection_algebraic {x y : K} (hy : y ∈ affine x) (hz : y ∈ other x) :
    IsAlgebraic F y := by
  suffices y ∈ (integralClosure F K).toSubring from
    ((mem_integralClosure_iff F K).mp this).isAlgebraic
  by_contra hn
  obtain ⟨V,_,he⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  apply he
  rcases V.mem_or_inv_mem x with h|h
  · exact normalization_iff_values.mp hy V (by simpa using h)
  · exact normalization_iff_values.mp hz V (by simpa using h)

theorem intersection_eq {x : K} (p : Points x) :
    affine x ⊓ other x = LinearMap.range (Algebra.linearMap F K) := by
  ext y
  constructor
  · rintro ⟨hy,hz⟩
    exact constant_field p y (intersection_algebraic hy hz)
  · rintro ⟨c,rfl⟩
    exact ⟨(normalization {x}).algebraMap_mem c,(normalization {x⁻¹}).algebraMap_mem c⟩

theorem finite_intersection {x : K} (p : Points x) :
    FiniteDimensional F ↥(affine x ⊓ other x) := by
  rw [intersection_eq p]
  infer_instance

theorem principal_kernel {x : K} (p : Points x)
    {V : Type} [AddCommGroup V] [Module F V] (u : K →ₗ[F] V)
    (h : ∀ y ∈ affine x, u y = 0 ↔ y ∈ other x) :
    FiniteDimensional F (LinearMap.ker (u.domRestrict (affine x))) ∧
    finrank F (LinearMap.ker (u.domRestrict (affine x))) = 1 := by
  have he : affine x ⊓ LinearMap.ker u = affine x ⊓ other x := by
    ext y
    exact and_congr_right (fun hy => h y hy)
  letI := finite_intersection p
  let Z := LinearMap.ker (u.domRestrict (affine x))
  let f := (affine x).subtype.domRestrict Z
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext he)
  have hr : LinearMap.range f = affine x ⊓ other x := by
    rw [LinearMap.range_domRestrict]
    change Z.map (affine x).subtype = _
    rw [show Z = _ from LinearMap.ker_domRestrict _ _,Submodule.map_comap_subtype,he]
  let e := LinearEquiv.ofInjective f hf
  haveI : FiniteDimensional F (LinearMap.range f) := by rw [hr]; infer_instance
  refine ⟨FiniteDimensional.of_injective e.toLinearMap e.injective,?_⟩
  change finrank F Z = _
  rw [e.finrank_eq,hr,constants_dimension p]

end
end UnitDistance.Ihara.Curve
