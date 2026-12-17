module

public import Ihara.OrderBound
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Valuation.Discrete.RankOne
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section

/-!
# Normalized order on a finite Galois extension of Laurent series

Divide the order of the field norm by the degree. The triangle
inequality follows from multiplicativity of the spectral norm over a
complete field. No choice of topology on the extension enters the result.
-/

namespace Ihara.Ram
noncomputable section
set_option autoImplicit false
open Module HahnSeries LaurentSeries WithZero Valuation

section
variable (F : Type) {L : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

theorem norm_power (x : L) :
    ‖Algebra.norm F x‖ = spectralNorm F L x ^ Fintype.card Gal(L/F) := by
  rw [← spectralNorm_extends (L := L),Algebra.norm_eq_prod_automorphisms,
    ← spectralMulAlgNorm_def,map_prod]
  simp only [spectralMulAlgNorm_def,← spectralNorm_eq_of_equiv,
    Finset.prod_const,Finset.card_univ]

theorem norm_max (x y : L) :
    ‖Algebra.norm F (x+y)‖ ≤ max ‖Algebra.norm F x‖ ‖Algebra.norm F y‖ := by
  rw [norm_power,norm_power,norm_power]
  rcases le_total (spectralNorm F L x) (spectralNorm F L y) with h|h
  · exact le_max_of_le_right (pow_le_pow_left₀ (spectralNorm_nonneg _)
      ((isNonarchimedean_spectralNorm x y).trans (max_le h le_rfl)) _)
  · exact le_max_of_le_left (pow_le_pow_left₀ (spectralNorm_nonneg _)
      ((isNonarchimedean_spectralNorm x y).trans (max_le le_rfl h)) _)

end

section
variable (k : Type) [Field k]

theorem series_discrete : IsRankOneDiscrete (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰) := by
  let v : Valuation k⸨X⸩ ℤᵐ⁰ := Valued.v
  have : Nontrivial v.valueGroup := by
    rw [Subgroup.nontrivial_iff_exists_ne_one]
    obtain ⟨a,ha⟩ := exists_ne (1 : ℤᵐ⁰ˣ)
    exact ⟨a,v.mem_valueGroup (valuation_surjective k a),ha⟩
  exact IsRankOneDiscrete.mk' v

private def rank_one : RankOne (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰) := by
  let _ := series_discrete k
  exact IsRankOneDiscrete.rankOne _ (e := 2) (by norm_num)

theorem order_of_le {x y : k⸨X⸩} (hx : x ≠ 0) (h : Valued.v x ≤ Valued.v y) :
    y.order ≤ x.order := by
  have hy : Valued.v y ≤ exp (-y.order) :=
    (valuation_le_iff_coeff_lt_eq_zero k).mpr (fun _ h => coeff_eq_zero_of_lt_order h)
  by_contra! h'
  exact hx (coeff_order_eq_zero.mp (coeff_zero_of_lt_valuation k (h.trans hy) h'))

variable (L : Type) [Field L] [Algebra k⸨X⸩ L] [FiniteDimensional k⸨X⸩ L] [IsGalois k⸨X⸩ L]

private theorem order_norm_add (x y : L) (hn : x+y ≠ 0) :
    min (Algebra.norm k⸨X⸩ x).order (Algebra.norm k⸨X⸩ y).order ≤
      (Algebra.norm k⸨X⸩ (x+y)).order := by
  let _ := rank_one k
  open scoped Valued in
    have h := norm_max k⸨X⸩ x y
    rcases le_max_iff.mp h with h|h
    · exact min_le_of_left_le (order_of_le k (Algebra.norm_ne_zero_iff.mpr hn)
        (Valued.toNormedField.norm_le_iff.mp h))
    · exact min_le_of_right_le (order_of_le k (Algebra.norm_ne_zero_iff.mpr hn)
        (Valued.toNormedField.norm_le_iff.mp h))

def order : OrderFn L where
  v x := ((Algebra.norm k⸨X⸩ x).order : ℚ) / finrank k⸨X⸩ L
  zero := by simp
  mul := by
    intro x y hx hy
    rw [map_mul,order_mul (Algebra.norm_ne_zero_iff.mpr hx)
      (Algebra.norm_ne_zero_iff.mpr hy),Int.cast_add,add_div]
  add := by
    intro x y _ _ hn
    have h := order_norm_add k L x y hn
    have hp : 0 < (finrank k⸨X⸩ L : ℚ) := by exact_mod_cast finrank_pos
    rcases min_le_iff.mp h with h|h
    · exact min_le_of_left_le (div_le_div_of_nonneg_right (Int.cast_le.mpr h) hp.le)
    · exact min_le_of_right_le (div_le_div_of_nonneg_right (Int.cast_le.mpr h) hp.le)

theorem order_base (x : k⸨X⸩) : (order k L).v (algebraMap k⸨X⸩ L x) = x.order := by
  have hp : (finrank k⸨X⸩ L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  change ((Algebra.norm k⸨X⸩ _).order : ℚ) / _ = _
  rw [Algebra.norm_algebraMap,order_pow,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
  exact mul_div_cancel_left₀ _ hp

theorem order_aut (g : Gal(L/k⸨X⸩)) (x : L) : (order k L).v (g x) = (order k L).v x := by
  have hn : Algebra.norm k⸨X⸩ (g x) = Algebra.norm k⸨X⸩ x := by
    apply (algebraMap k⸨X⸩ L).injective
    rw [Algebra.norm_eq_prod_automorphisms,Algebra.norm_eq_prod_automorphisms]
    exact Fintype.prod_equiv (Equiv.mulRight g) _ _ fun _ => rfl
  simp only [order,hn]

end
end
end Ihara.Ram
