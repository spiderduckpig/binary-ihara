module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Henselian
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-! Extension of formal substitution through a finite separable field.
The local algebra structure on the power series ring is the one given
by the chosen substitution. -/
namespace UnitDistance.BinaryTower.Slope.Hasse
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section

variable {K E P : Type} [Field K] [Field E] [Algebra K E]
    [CommRing P] [Algebra K P] (π : P →ₐ[K] E)

theorem lift_root (I : Ideal P) [HenselianRing P I] (h : ∀ z, z ∈ I ↔ π z = 0)
    (hu : ∀ z, π z ≠ 0 → IsUnit z) {p : K[X]} (hm : p.Monic) (hs : p.Separable)
    {x : E} (hx : aeval x p = 0) (y : P) (hy : π y = x) :
    ∃ z : P, aeval z p = 0 ∧ π z = x := by
  let f := p.map (algebraMap K P)
  have he : f.eval y ∈ I := by
    rw [h]
    change π ((p.map (algebraMap K P)).eval y) = _
    rw [eval_map_algebraMap,← aeval_algHom_apply,hy,hx]
  have hd : IsUnit (f.derivative.eval y) := by
    apply hu
    unfold f
    rw [derivative_map,eval_map_algebraMap,← aeval_algHom_apply,hy]
    exact hs.aeval_derivative_ne_zero hx
  obtain ⟨z,hz,hz'⟩ := HenselianRing.is_henselian (I:=I) f (hm.map _) y he
    (hd.map (Ideal.Quotient.mk I))
  rw [h,map_sub,sub_eq_zero,hy] at hz'
  exact ⟨z,by rwa [IsRoot.def,show f = p.map (algebraMap K P) from rfl,eval_map_algebraMap] at hz,hz'⟩

variable [FiniteDimensional K E] [Algebra.IsSeparable K E]

theorem split (I : Ideal P) [HenselianRing P I] (h : ∀ z, z ∈ I ↔ π z = 0)
    (hu : ∀ z, π z ≠ 0 → IsUnit z) (hp : Function.Surjective π) :
    ∃ w : E →ₐ[K] P, ∀ a, π (w a) = a := by
  let b := Field.powerBasisOfFiniteOfSeparable K E
  obtain ⟨y,hy⟩ := hp b.gen
  obtain ⟨z,hz,he⟩ := lift_root π I h hu (minpoly.monic (IsIntegral.of_finite K b.gen))
    (Algebra.IsSeparable.isSeparable K b.gen) (minpoly.aeval K b.gen) y hy
  let w := b.lift z hz
  have hh : π.comp w = AlgHom.id K E := by
    apply b.algHom_ext
    rw [AlgHom.comp_apply,show w = b.lift z hz from rfl,PowerBasis.lift_gen,he]
    rfl
  exact ⟨w,fun a => DFunLike.congr_fun hh a⟩

theorem extend (q : K →+* PowerSeries E)
    (hq : ∀ z, PowerSeries.constantCoeff (q z) = algebraMap K E z) :
    ∃ w : E →+* PowerSeries E,
      (∀ a, PowerSeries.constantCoeff (w a) = a) ∧
      (∀ z, w (algebraMap K E z) = q z) := by
  letI : Algebra K (PowerSeries E) := q.toAlgebra
  let π' : PowerSeries E →ₐ[K] E := { PowerSeries.constantCoeff with commutes' := hq }
  obtain ⟨w,hw⟩ := split π' (Ideal.span {PowerSeries.X})
    (fun z => by rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]; rfl)
    (fun z hz => PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hz))
    (fun a => ⟨PowerSeries.C a,PowerSeries.constantCoeff_C _⟩)
  exact ⟨w.toRingHom,hw,w.commutes⟩

end
end UnitDistance.BinaryTower.Slope.Hasse
