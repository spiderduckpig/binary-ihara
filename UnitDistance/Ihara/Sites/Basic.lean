module

public import UnitDistance.Ihara.Six.Interface
public import Ihara.LaurentPlace
public import Ihara.ModelTuples
public import Ihara.TraceInertia
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

@[expose] public section

/-!
# Local prescriptions on the binary chart

We work in the separable closure of the seed field. Each local prescription
comes with a finite Galois model and a normalized trace bound. Retaining the
group identification lets one use the same group in a local representation
and as a quotient of the absolute Galois group of the completion.
-/

namespace UnitDistance.Ihara.Sites
open _root_.Ihara _root_.Ihara.Ram LaurentSeries Curve Six Module
open scoped Series
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2300

structure Model (R : Type) [Field R] where
  E : Type
  [field : Field E]
  [alg : Algebra R⸨X⸩ E]
  [dim : FiniteDimensional R⸨X⸩ E]
  [gal : IsGalois R⸨X⸩ E]
  P : Type
  [group : Group P]
  [finite : Finite P]
  σ : P ≃* Gal(E/R⸨X⸩)
  b : ℚ
  trace : TraceBound R⸨X⸩ (order R E) b

attribute [instance] Model.field Model.alg Model.dim Model.gal Model.group Model.finite

variable {S : Type} {f : S → ℕ} {n g₀ : ℕ} (s : SeedData S f n g₀)

abbrev O := ↥(normalization {s.t})
abbrev Ω := SeparableClosure s.K

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem fraction : IsFractionRing (O s) s.K := by
  let := s.frame.separating.finite
  exact integralClosure.isFractionRing_of_finite_extension
    (A := ↥(Algebra.adjoin F {s.t})) (IntermediateField.adjoin F {s.t}) s.K

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem closed : IsIntegrallyClosed (O s) := by
  let := s.frame.separating.finite
  exact integralClosure.isIntegrallyClosedOfFiniteExtension
    (R := ↥(Algebra.adjoin F {s.t})) (L := s.K) (IntermediateField.adjoin F {s.t})

abbrev Γ := asClosure.GroupOfCover 2 (O s) s.K (Ω s)

theorem scalarH2 : ScalarH2 (ZMod 2) (Γ s) := by
  let := fraction s
  let := closed s
  exact asClosure.vanishing 2 (O s) s.K (Ω s)

theorem compact : CompactSpace (Γ s) := by infer_instance

-- Use the same prime-field action as the regular Laurent lattice.
local instance (priority := high) scalar (R : Type) [Field R] [CharP R 2] :
    Module (ZMod 2) R⸨X⸩ := (Series.seriesPrime R).toModule

variable (M : ∀ i, Model (s.R i))

abbrev data (i : s.I) : PlaceData 2 s.K (Ω s) (M i).P :=
  PlaceData.ofFinite 2 (Ω s) (s.loc i) (Laurent.regular 2 (s.R i)) (M i).σ

def concrete (i : s.I) : (data s M i).Concrete (M i).σ :=
  PlaceData.concrete 2 (Ω s) (s.loc i) (Laurent.regular 2 (s.R i)) (M i).σ

abbrev places := PlaceData.places (O s) (data s M)

theorem compact_local (i : s.I) : CompactSpace ((places s M).H i) := by
  change CompactSpace Gal((data s M i).Ψ/(data s M i).F)
  infer_instance

theorem regular (i : s.I) (x : (data s M i).F) :
    x ∈ (data s M i).regular.U ↔ (s.P i).ν x ≤ 1 :=
  (Laurent.regular_iff 2 (s.R i) x).trans (Series.integral_iff x).symm

/-- A single marked rational point rules out a primitive of 1. -/
theorem detects : PlaceData.DetectsOne (data s M) := by
  let j : Fin n := ⟨0,s.positive⟩
  let i := s.split j
  exact ⟨i, no_primitive 2 (s.R i)⸨X⸩ (PowerSeries (s.R i))
    ((s.points j).res.comp (Series.includeWhole (s.loc i)))⟩

end
end UnitDistance.Ihara.Sites
