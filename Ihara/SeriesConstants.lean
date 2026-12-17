module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

/-!
# Extending the constants of a Laurent series field

Apply the field embedding to the coefficients. Every basis of the
extension of constants gives a basis of the series extension. Each
automorphism of the constants acts coefficientwise, preserving the
order of every series.
-/

namespace Ihara.Laurent
noncomputable section
set_option autoImplicit false
open HahnSeries LaurentSeries Module

variable {k N : Type} [Field k] [Field N]

def coefficients (f : k →+* N) : k⸨X⸩ →+* N⸨X⸩ where
  toFun x := x.map f
  map_zero' := by ext; simp
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

theorem coeff_apply (f : k →+* N) (z : k⸨X⸩) (i : ℤ) :
    (coefficients f z).coeff i = f (z.coeff i) := rfl

theorem coeff_single (f : k →+* N) (i : ℤ) (x : k) :
    coefficients f (single i x) = single i (f x) := by
  ext j
  by_cases hj : j = i
  · subst j
    rw [coeff_apply,coeff_single_same,coeff_single_same]
  · rw [coeff_apply,coeff_single_of_ne hj,coeff_single_of_ne hj,map_zero]

theorem coeff_order (f : k →+* N) (z : k⸨X⸩) :
    (coefficients f z).order = z.order := by
  by_cases hz : z = 0
  · rw [hz,map_zero,order_zero,order_zero]
  have hn := (map_ne_zero_iff (coefficients f) (coefficients f).injective).mpr hz
  apply le_antisymm
  · apply order_le_of_coeff_ne_zero
    rw [coeff_apply,map_ne_zero_iff _ f.injective]
    exact mt coeff_order_eq_zero.mp hz
  · apply order_le_of_coeff_ne_zero
    rw [← map_ne_zero_iff f f.injective,← coeff_apply]
    exact mt coeff_order_eq_zero.mp hn

variable (k N) [Algebra k N]

abbrev constants : Algebra k⸨X⸩ N⸨X⸩ := (coefficients (algebraMap k N)).toAlgebra

attribute [local instance] constants

theorem algebra_coeff (z : k⸨X⸩) (i : ℤ) :
    (algebraMap k⸨X⸩ N⸨X⸩ z).coeff i = algebraMap k N (z.coeff i) := rfl

theorem algebra_single (i : ℤ) (x : k) :
    algebraMap k⸨X⸩ N⸨X⸩ (single i x) = single i (algebraMap k N x) :=
  coeff_single _ _ _

theorem algebra_order (z : k⸨X⸩) : (algebraMap k⸨X⸩ N⸨X⸩ z).order = z.order :=
  coeff_order _ _

section
variable {k N} {ι : Type} [Fintype ι] (b : Basis ι k N)

def basisVector (i : ι) : N⸨X⸩ := single 0 (b i)

theorem expansion (c : ι → k⸨X⸩) (n : ℤ) :
    (∑ i, c i • basisVector b i).coeff n = ∑ i, (c i).coeff n • b i := by
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def,basisVector,coeff_mul_single_zero,algebra_coeff,Algebra.smul_def]

theorem independent : LinearIndependent k⸨X⸩ (basisVector b) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  ext n
  have h := expansion b c n
  rw [hc,coeff_zero] at h
  exact Fintype.linearIndependent_iff.mp b.linearIndependent _ h.symm i

theorem span_basis : ⊤ ≤ Submodule.span k⸨X⸩ (Set.range (basisVector b)) := by
  intro z _
  let c : ι → k⸨X⸩ := fun i => z.map (b.coord i)
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨c,?_⟩
  ext n
  rw [expansion]
  exact b.sum_repr _

def liftedBasis : Basis ι k⸨X⸩ N⸨X⸩ := Basis.mk (independent b) (span_basis b)

end

variable [FiniteDimensional k N]

theorem finite_constants : FiniteDimensional k⸨X⸩ N⸨X⸩ :=
  Module.Finite.of_basis (liftedBasis (finBasis k N))

theorem constants_degree : finrank k⸨X⸩ N⸨X⸩ = finrank k N := by
  rw [finrank_eq_card_basis (liftedBasis (finBasis k N)),Fintype.card_fin]

end
end Ihara.Laurent
