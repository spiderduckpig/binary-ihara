module

public import Ihara.GaloisOrder
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

@[expose] public section

/-!
# The integral lattice of a local extension

The normalized order gives the integral closure of the power series
ring. To descend an equation, first form the orbit polynomial in the
valuation ring and then use invariance of its coefficients.
-/

namespace Ihara.Ram
noncomputable section
set_option autoImplicit false
open Module HahnSeries LaurentSeries
open scoped PowerSeries

variable {k : Type} [Field k]

theorem order_nonneg_iff (x : k⸨X⸩) : 0 ≤ x.order ↔ Valued.v x ≤ 1 := by
  rw [valuation_le_iff_coeff_lt_log_eq_zero k one_ne_zero,WithZero.log_one,neg_zero]
  refine ⟨fun hx i hi => coeff_eq_zero_of_lt_order (hi.trans_le hx),fun h => ?_⟩
  by_contra! hn
  have h' := coeff_order_eq_zero.mp (h _ hn)
  rw [h',order_zero] at hn
  exact lt_irrefl _ hn

theorem order_regular_iff (x : k⸨X⸩) :
    0 ≤ x.order ↔ ∃ a : k⟦X⟧, algebraMap k⟦X⟧ k⸨X⸩ a = x := by
  rw [order_nonneg_iff,val_le_one_iff_eq_coe]
  rfl

theorem power_regular (a : k⟦X⟧) : 0 ≤ (algebraMap k⟦X⟧ k⸨X⸩ a).order :=
  (order_regular_iff _).mpr ⟨a,rfl⟩

variable (k) (L : Type) [Field L] [Algebra k⸨X⸩ L] [FiniteDimensional k⸨X⸩ L]
    [IsGalois k⸨X⸩ L] [Algebra k⟦X⟧ L] [IsScalarTower k⟦X⟧ k⸨X⸩ L]

open Polynomial MulSemiringAction in
theorem integral_of_order {x : L} (hx : (order k L).AtLeast 0 x) : IsIntegral k⟦X⟧ x := by
  let O := (order k L).ringOfIntegers
  have hr (g : Gal(L/k⸨X⸩)) : g x ∈ O := by
    apply (order k L).atLeast_zero.mpr
    rw [order_aut]
    exact (order k L).atLeast_zero.mp hx
  have hp : MulSemiringAction.charpoly Gal(L/k⸨X⸩) x ∈ lifts O.subtype := by
    refine (mem_lifts _).mpr
      ⟨∏ g : Gal(L/k⸨X⸩), (X - Polynomial.C (⟨g x,hr g⟩ : O)),?_⟩
    rw [Polynomial.map_prod,MulSemiringAction.charpoly_eq]
    apply Finset.prod_congr rfl
    intro g _
    rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    rfl
  have hq : MulSemiringAction.charpoly Gal(L/k⸨X⸩) x ∈ lifts (algebraMap k⟦X⟧ L) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro n
    obtain ⟨b,hb⟩ := (lifts_iff_coeff_lifts _).mp hp n
    have hfix : ∀ g : Gal(L/k⸨X⸩), g b.val = b.val := by
      intro g
      change g (O.subtype b) = O.subtype b
      rw [hb]
      exact smul_coeff_charpoly x n g
    obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
    have hna : 0 ≤ a.order := by
      have h := ((order k L).atLeast_zero (x := b.val)).mp b.property
      rw [← ha,order_base] at h
      exact_mod_cast h
    obtain ⟨r,hr⟩ := (order_regular_iff _).mp hna
    refine ⟨r,?_⟩
    rw [IsScalarTower.algebraMap_apply k⟦X⟧ k⸨X⸩ L,hr,ha]
    exact hb
  obtain ⟨f,hf,_,hm⟩ := lifts_and_natDegree_eq_and_monic hq (monic_charpoly _ x)
  exact ⟨f,hm,by rw [← eval_map,hf,eval_charpoly]⟩

theorem order_of_integral {x : L} (hx : IsIntegral k⟦X⟧ x) : (order k L).AtLeast 0 x := by
  have hn := Algebra.isIntegral_norm (K := k⸨X⸩) hx
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hn
  apply (order k L).atLeast_zero.mpr
  change 0 ≤ ((Algebra.norm k⸨X⸩ x).order : ℚ) / _
  rw [← ha]
  exact div_nonneg (by exact_mod_cast power_regular a) (by positivity)

theorem order_integral (x : L) :
    (order k L).AtLeast 0 x ↔ IsIntegral k⟦X⟧ x :=
  ⟨integral_of_order k L,order_of_integral k L⟩

end
end Ihara.Ram
