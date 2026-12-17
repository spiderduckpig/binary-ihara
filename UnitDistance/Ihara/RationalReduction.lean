module

public import UnitDistance.Ihara.SmoothPlace
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

/-!
# Reduction of rational functions at a finite parameter

Coprime numerators and denominators show that an integral rational
function specializes into the field of the parameter. Conversely every
element there lifts. The parameter may be x or its inverse.
-/
namespace UnitDistance.Ihara.Residue
open Series Seed LaurentSeries Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {A K : Type} [Field A] [Algebra k A] [Field K] [CharP K 2] [Algebra k K]
  {x : A} {a : K} {s t : K⸨X⸩}

theorem reduced_fraction {y : A} (h : Transcendental k x) (hy : y ∈ Seed.rational x) :
    ∃ b c : k[X], c ≠ 0 ∧ IsCoprime b c ∧ y = aeval x b / aeval x c := by
  obtain ⟨q,hq⟩ := (RatFunc.algEquivOfTranscendental x h).surjective (⟨y,hy⟩ : Seed.rational x)
  refine ⟨q.num,q.denom,q.denom_ne_zero,q.isCoprime_num_denom,?_⟩
  rw [← RatFunc.algEquivOfTranscendental_apply x h q,hq]

theorem reduce_rational (hs : Transcendental k s) (ha : Red s a)
    {y : K⸨X⸩} (hy : y ∈ Seed.rational s) (hi : val K y ≤ 1) :
    ∃ r : Seed.rational a, Red y r.val := by
  obtain ⟨b,c,hc,hbc,he⟩ := reduced_fraction hs hy
  have hn : aeval s c ≠ 0 := by
    intro h
    exact hc (transcendental_iff_injective.mp hs (h.trans (map_zero _).symm))
  have hb := ha.polynomial b
  have hd := ha.polynomial c
  have hu : aeval a c ≠ 0 := by
    intro hz
    have hnb := (aeval_ne_zero_of_isCoprime hbc a).resolve_right (not_not.mpr hz)
    have hv : val K (y*aeval s c) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le hi).trans_lt
        (Red.small.mp (hz ▸ hd))
    rw [he,div_mul_cancel₀ _ hn,hb.unit hnb] at hv
    exact lt_irrefl _ hv
  have mem (q : k[X]) : aeval a q ∈ Seed.rational a := by
    let z := aeval (gen a) q
    have hz : (z : K) = aeval a q := (aeval_algHom_apply (Seed.rational a).val _ _).symm
    exact hz ▸ z.property
  refine ⟨⟨_,div_mem (mem b) (mem c)⟩,?_⟩
  change Red y (aeval a b/aeval a c)
  rw [he,div_eq_mul_inv,div_eq_mul_inv]
  exact hb.mul (hd.inv hu)

theorem red_fraction (f : A →ₐ[k] K⸨X⸩) {z : A} (h : Red (f z) a)
    (r : Seed.rational a) : ∃ u, Red (f u) r.val := by
  obtain ⟨b,c,hbc⟩ := (IntermediateField.mem_adjoin_simple_iff k r.val).mp r.property
  by_cases hc : aeval a c = 0
  · rw [hc,div_zero] at hbc
    exact ⟨0,by rw [map_zero,hbc]; exact Red.zero⟩
  refine ⟨aeval z b / aeval z c,?_⟩
  rw [map_div₀,← aeval_algHom_apply,← aeval_algHom_apply,hbc,div_eq_mul_inv,div_eq_mul_inv]
  exact (h.polynomial b).mul ((h.polynomial c).inv hc)

theorem rational_mem (h : Transcendental k x) (ht : Transcendental k t)
    (hts : t ∈ Seed.rational s) (z : Seed.rational x) :
    specialize h ht z ∈ Seed.rational s := by
  have hle : Seed.rational t ≤ Seed.rational s :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hts)
  exact hle (((RatFunc.algEquivOfTranscendental t ht)
    ((RatFunc.algEquivOfTranscendental x h).symm z))).property

theorem shifted_value (d : ℕ) (hd : Nat.card K = 2^d) [Finite K] (a : K) :
    val K ((inc K (shifted a))^(2^d : ℕ) + inc K (shifted a)) = val K (param K) := by
  letI := Fintype.ofFinite K
  have hm : Fintype.card K = 2^d := Nat.card_eq_fintype_card.symm.trans hd
  have hq : 1 < (2^d : ℕ) := hm ▸ Fintype.one_lt_card
  have he : a^(2^d : ℕ) = a := by rw [← hm]; exact FiniteField.pow_card a
  have hz : (inc K (shifted a))^(2^d : ℕ) + inc K (shifted a) =
      param K ^ (2^d : ℕ) + param K := by
    rw [shifted,map_add,add_pow_char_pow (p:=2),← map_pow,← map_pow,he]
    unfold param
    linear_combination Code.twice (inc K (PowerSeries.C a))
  rw [hz]
  apply (val K).map_add_eq_of_lt_right
  rw [map_pow]
  exact pow_lt_self_of_lt_one₀ ((val K).pos_iff.mpr (param_ne K)) (param_small K) hq

end
end UnitDistance.Ihara.Residue
