module

public import UnitDistance.Ihara.Six.Support
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

/-!
# Rational principal parts at variable finite support

The denominator test and Bézout argument of the rational-line proof
work with any finite family of pairwise distinct monic irreducibles.
Completing in the shifted coordinates leaves the principal parts unchanged.
-/
namespace UnitDistance.Ihara.Six.Support
open Seed Curve Series LaurentSeries Polynomial Triangular Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096

variable {A : Type} [Fintype A] (s : Support A)
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {μ : Valuation F₀ Γ}

theorem unit (hx : μ indet ≤ 1) {i : A} (hi : μ (aeval indet (s.p i)) < 1)
    {b : k[X]} (hb : ¬ s.p i ∣ b) : μ (aeval indet b) = 1 :=
  Line.coprime_unit hx (((s.pt i).irreducible.isCoprime_or_dvd b).resolve_right hb) hi

theorem test (hx : μ indet ≤ 1) {i : A} (hi : μ (aeval indet (s.p i)) < 1)
    {a b : k[X]} (hb : b ≠ 0) (hab : IsCoprime a b) :
    μ (aeval indet a / aeval indet b) ≤ 1 ↔ ¬ s.p i ∣ b := by
  rw [map_div₀,div_le_one₀ (μ.pos_iff.mpr (Line.nonzero trans hb))]
  constructor
  · intro he hd
    have hm : μ (aeval indet b) < 1 := by
      obtain ⟨c,rfl⟩ := hd
      rw [map_mul,map_mul]
      exact (mul_le_of_le_one_right zero_le (aeval_bound hx _)).trans_lt hi
    exact hm.not_ge ((Line.coprime_unit hx hab.symm hm) ▸ he)
  · intro hd
    rw [s.unit hx hi hd]
    exact aeval_bound hx _

theorem other_chart (z : F₀) (hz : z ∈ overlap s.t)
    (hr : ∀ i, s.ν i z ≤ 1) : z ∈ other s.t := by
  apply reciprocal_criterion hz
  intro V hv
  have ht : 1 < V.valuation s.t :=
    lt_of_not_ge fun h => hv ((V.valuation_le_one_iff _).mp h)
  obtain ⟨a,b,hb,hc,he⟩ := Residue.reduced_fraction trans (generates z)
  apply (V.valuation_le_one_iff _).mp
  rw [he]
  rcases le_or_gt (V.valuation indet) 1 with hx|hx
  · have hf : ∃ i, V.valuation (aeval indet (s.p i)) < 1 := by
      by_contra hn
      have hm (i : A) : V.valuation (aeval indet (s.p i)) = 1 :=
        le_antisymm (aeval_bound hx _) (le_of_not_gt fun h => hn ⟨i,h⟩)
      have hq : V.valuation (aeval indet s.Q) = 1 := by
        rw [Q,map_prod,map_prod]
        exact Finset.prod_eq_one fun i _ => hm i
      apply ht.not_ge
      apply V.valuation.map_add_le hx
      rw [map_pow,map_inv₀,hq,inv_one,one_pow]
    obtain ⟨i,hi⟩ := hf
    rw [s.test hx hi hb hc,← s.test (s.finite i) (s.small i) hb hc,← he]
    exact hr _
  · by_cases ha : a = 0
    · simp [ha]
    rw [Line.infinity_test hx trans ha hb,← Line.infinity_test s.infinity trans ha hb,← he]
    exact hr _

theorem polynomial_part (z : F₀) :
    ∃ p : k[X], s.ν none (z - aeval indet p) ≤ 1 := by
  obtain ⟨a,b,hb,_,hz⟩ := Residue.reduced_fraction trans (generates z)
  have he : z - aeval indet (a/b) = aeval indet (a%b) / aeval indet b := by
    have hd := congrArg (aeval indet) (EuclideanDomain.div_add_mod a b)
    rw [map_add,map_mul] at hd
    have hne := Line.nonzero trans hb
    rw [hz]
    field_simp
    linear_combination -hd
  refine ⟨a/b,?_⟩
  rw [he]
  by_cases hm : a%b = 0
  · simp [hm]
  apply (Line.infinity_test (s.infinity) trans hm hb).mpr
  exact natDegree_le_of_degree_le ((degree_mod_lt a hb).le.trans degree_le_natDegree)

theorem finite_part (i : A) (z : F₀) :
    ∃ u ∈ normalization {s.t}, s.ν (some i) (z-u) ≤ 1 ∧
      ∀ j : A, j ≠ i → s.ν (some j) u ≤ 1 := by
  obtain ⟨a,b,hb,_,hz⟩ := Residue.reduced_fraction trans (generates z)
  let n := multiplicity (s.p i) b
  have hd : 0 < (s.p i).degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (s.pt i).positive
  obtain ⟨c,hbc,hc⟩ := (finiteMultiplicity_of_degree_pos_of_monic hd (s.pt i).monic
    hb).exists_eq_pow_mul_and_not_dvd
  have hcop : IsCoprime ((s.p i)^n) c :=
    (((s.pt i).irreducible.isCoprime_or_dvd c).resolve_right hc).pow_left
  obtain ⟨u,v,huv⟩ := hcop
  let w := aeval indet (a*v) / aeval indet (s.p i)^n
  have hn := pow_ne_zero n (Line.nonzero trans (s.pt i).irreducible.ne_zero)
  have hn' : aeval indet c ≠ 0 := Line.nonzero trans (fun h => hc (h ▸ dvd_zero _))
  have he : z-w = aeval indet (a*u) / aeval indet c := by
    have h := congrArg (aeval indet) huv
    simp only [map_add,map_mul,map_pow,map_one] at h
    rw [hz,hbc]
    unfold w
    simp only [map_mul,map_pow]
    change aeval indet a / (aeval indet (s.p i)^n * aeval indet c) - _ = _
    field_simp
    linear_combination -aeval indet a * h
  refine ⟨w,?_,?_,?_⟩
  · unfold w
    rw [div_eq_mul_inv,← inv_pow]
    exact (normalization _).mul_mem (s.affine_poly _) ((normalization _).pow_mem (s.affine_inv i) n)
  · rw [he,map_div₀,s.unit (s.finite i) (s.small i) hc,div_one]
    exact aeval_bound (s.finite i) _
  · intro j hj
    unfold w
    rw [map_div₀,map_pow,Line.coprime_unit (s.finite j) (s.coprime hj) (s.small j),one_pow,div_one]
    exact aeval_bound (s.finite j) _

theorem single (i : Option A) (z : F₀) :
    ∃ u ∈ normalization {s.t}, s.ν i (z-u) ≤ 1 ∧
      ∀ j : Option A, j ≠ i → s.ν j u ≤ 1 := by
  cases i with
  | none =>
    obtain ⟨p,hp⟩ := s.polynomial_part z
    refine ⟨_,s.affine_poly p,hp,?_⟩
    rintro (_|j) hj
    · contradiction
    exact aeval_bound (s.finite j) _
  | some i =>
    obtain ⟨u,hu,hi,hj⟩ := s.finite_part i z
    obtain ⟨p,hp⟩ := s.polynomial_part u
    refine ⟨_,(normalization _).sub_mem hu (s.affine_poly p),?_,?_⟩
    · rw [show z-(u-aeval indet p) = (z-u)+aeval indet p by ring]
      exact (s.ν _).map_add_le hi (aeval_bound (s.finite i) _)
    · rintro (_|j) h
      · exact hp
      exact (s.ν _).map_sub_le (hj j (fun he => h (congrArg some he)))
        (aeval_bound (s.finite j) _)

abbrev P (i : Option A) := (s.slot i).P

theorem dense (i : Option A) (y : (s.P i).W) :
    ∃ z, Place.read s.P z i = y := by
  obtain ⟨v,rfl⟩ := (s.P i).B.mkQ_surjective y
  have h : ∃ z, (s.P i).ν (v - (s.P i).loc z) ≤ 1 := by
    cases i with
    | none => exact Point.infinity_approx v
    | some i => exact (s.pt i).approx v
  obtain ⟨z,hz⟩ := h
  exact ⟨z,((s.P i).part_eq _ _ |>.mpr hz).symm⟩

theorem onto : Function.Surjective ((Place.read s.P).domRestrict (affine s.t)) := by
  classical
  intro y
  choose z hz using fun i => s.dense i (y i)
  choose u hu hi hj using fun i => s.single i (z i)
  have hm : ∑ i, u i ∈ affine s.t := (affine s.t).sum_mem fun i _ => hu i
  refine ⟨⟨_,hm⟩,?_⟩
  change Place.read s.P (∑ i, u i) = y
  rw [map_sum]
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · rw [← hz i]
    symm
    apply ((s.P i).part_eq _ _).mpr
    rw [← map_sub]
    exact hi i
  · intro j _ h
    exact ((s.P i).part_zero _).mpr (hj j i h.symm)
  · simp

theorem start : Euler ((Place.read s.P).domRestrict (affine s.t)) (-1) := by
  have pt : Points s.t := Place.Rational.point (Series.rational Point.infinity.loc) (s.poles none)
  obtain ⟨hf,hd⟩ := principal_kernel pt (Place.read s.P) (by
    intro y hy
    rw [Place.read_zero]
    exact ⟨s.other_chart y (affine_le _ hy),fun h i => (s.poles i).regular h⟩)
  have ht := LinearMap.range_eq_top.mpr s.onto
  refine ⟨hf,?_,?_⟩
  · unfold Triangular.Q
    rw [ht]
    infer_instance
  · have hz : finrank k (Triangular.Q ((Place.read s.P).domRestrict (affine s.t))) = 0 := by
      unfold Triangular.Q
      rw [ht]
      exact finrank_zero_of_subsingleton
    rw [hz,hd]
    norm_num

def initial : Frame F₀ (Option A) s.t (-1) where
  slot := s.slot
  separating := s.separating
  poles := s.poles
  other_chart := s.other_chart
  euler := s.start

end
end UnitDistance.Ihara.Six.Support
