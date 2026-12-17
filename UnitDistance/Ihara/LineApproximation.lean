module

public import UnitDistance.Ihara.LineSupport
public import UnitDistance.Ihara.NormalizationMap
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

/-!
# Elementary approximation on the rational line

Clear the part of a reduced denominator coprime to the chosen prime
using Bézout, then subtract a polynomial to clear the part at infinity.
-/
namespace UnitDistance.Ihara.Line
open Seed Polynomial Curve WithZero
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {K Γ : Type} [Field K] [Algebra k K] [LinearOrderedCommGroupWithZero Γ] {x : K}

theorem affine_x (x : K) : x ∈ normalization {coord x} := by
  apply normalization_iff_values.mpr
  intro V h
  exact (V.valuation_le_one_iff _).mp
    (finite_bound ((V.valuation_le_one_iff _).mpr (h _ rfl)))

theorem affine_inv (h : Transcendental k x) (i : Prime) :
    (aeval x (poly i))⁻¹ ∈ normalization {coord x} := by
  apply normalization_iff_values.mpr
  intro V ht
  exact (V.valuation_le_one_iff _).mp
    (local_inverse h ((V.valuation_le_one_iff _).mpr (ht _ rfl)) i)

theorem affine_poly (x : K) (p : k[X]) : aeval x p ∈ normalization {coord x} := by
  apply normalization_iff_values.mpr
  intro V ht
  exact (V.valuation_le_one_iff _).mp
    (aeval_bound (finite_bound ((V.valuation_le_one_iff _).mpr (ht _ rfl))) _)

structure RationalLine (x : K) where
  transc : Transcendental k x
  generates : ∀ y, y ∈ Seed.rational x
  ν : Face → Valuation K ℤᵐ⁰
  above : ∀ i, Above (ν i) x i

namespace RationalLine
variable (s : RationalLine x)

theorem polynomial_part (z : K) :
    ∃ p : k[X], s.ν none (z - aeval x p) ≤ 1 := by
  obtain ⟨a,b,hb,_,hz⟩ := Residue.reduced_fraction s.transc (s.generates z)
  have he : z - aeval x (a/b) = aeval x (a%b) / aeval x b := by
    have hd := congrArg (aeval x) (EuclideanDomain.div_add_mod a b)
    rw [map_add,map_mul] at hd
    have hne := nonzero s.transc hb
    rw [hz]
    field_simp
    linear_combination -hd
  refine ⟨a/b,?_⟩
  rw [he]
  by_cases hm : a%b = 0
  · simp [hm]
  apply (infinity_test (s.above none) s.transc hm hb).mpr
  exact natDegree_le_of_degree_le ((degree_mod_lt a hb).le.trans degree_le_natDegree)

theorem finite_part (i : Prime) (z : K) :
    ∃ u ∈ normalization {coord x}, s.ν (some i) (z-u) ≤ 1 ∧
      ∀ j : Prime, j ≠ i → s.ν (some j) u ≤ 1 := by
  obtain ⟨a,b,hb,_,hz⟩ := Residue.reduced_fraction s.transc (s.generates z)
  let n := multiplicity (poly i) b
  have hd : 0 < (poly i).degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [degree]; cases i <;> decide)
  obtain ⟨c,hbc,hc⟩ := (finiteMultiplicity_of_degree_pos_of_monic hd (monic i)
    hb).exists_eq_pow_mul_and_not_dvd
  have hcop : IsCoprime ((poly i)^n) c :=
    (((irreducible i).isCoprime_or_dvd c).resolve_right hc).pow_left
  obtain ⟨u,v,huv⟩ := hcop
  let w := aeval x (a*v) / aeval x (poly i)^n
  have hn := pow_ne_zero n (nonzero s.transc (irreducible i).ne_zero)
  have hn' : aeval x c ≠ 0 := nonzero s.transc (fun h => hc (h ▸ dvd_zero _))
  have he : z-w = aeval x (a*u) / aeval x c := by
    have h := congrArg (aeval x) huv
    simp only [map_add,map_mul,map_pow,map_one] at h
    rw [hz,hbc]
    unfold w
    simp only [map_mul,map_pow]
    change aeval x a / (aeval x (poly i)^n * aeval x c) - _ = _
    field_simp
    linear_combination -aeval x a * h
  refine ⟨w,?_,?_,?_⟩
  · unfold w
    rw [div_eq_mul_inv,← inv_pow]
    exact (normalization _).mul_mem (affine_poly x _) ((normalization _).pow_mem (affine_inv s.transc i) n)
  · rw [he,map_div₀,(s.above (some i)).unit hc,div_one]
    exact aeval_bound (s.above (some i)).1 _
  · intro j hj
    unfold w
    rw [map_div₀,map_pow,(s.above (some j)).other hj,one_pow,div_one]
    exact aeval_bound (s.above (some j)).1 _

theorem single (i : Face) (z : K) :
    ∃ u ∈ normalization {coord x}, s.ν i (z-u) ≤ 1 ∧
      ∀ j : Face, j ≠ i → s.ν j u ≤ 1 := by
  cases i with
  | none =>
    obtain ⟨p,hp⟩ := s.polynomial_part z
    refine ⟨_,affine_poly x p,hp,?_⟩
    rintro (_|j) hj
    · contradiction
    exact aeval_bound (s.above (some j)).1 _
  | some i =>
    obtain ⟨u,hu,hi,hj⟩ := s.finite_part i z
    obtain ⟨p,hp⟩ := s.polynomial_part u
    refine ⟨_,(normalization _).sub_mem hu (affine_poly x p),?_,?_⟩
    · rw [show z-(u-aeval x p) = (z-u)+aeval x p by ring]
      exact (s.ν _).map_add_le hi (aeval_bound (s.above (some i)).1 _)
    · rintro (_|j) h
      · exact hp
      exact (s.ν _).map_sub_le (hj j (fun he => h (congrArg some he)))
        (aeval_bound (s.above (some j)).1 _)

end RationalLine

end
end UnitDistance.Ihara.Line
