module

public import UnitDistance.Ihara.SeedOrder
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

/-!
# The cubic place and its value group on the rational subfield

An ideal of the polynomial subring in the ambient field is contained in
the nonunits of a valuation subring. This supplies the required valuation
directly, even on the algebraic closure. Bézout gives the base value group.
-/
namespace UnitDistance.Ihara.Seed
open Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000

abbrev k := ZMod 2
def cubic : k[X] := X^3 + X + 1

theorem cubic_degree : cubic.natDegree = 3 := by
  unfold cubic
  rw [← map_one (C : k →+* k[X]),natDegree_add_C,
    natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]

theorem cubic_irreducible : Irreducible cubic := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [cubic_degree]
    decide
  · have h : ∀ z : k, z^3 + z + 1 ≠ 0 := by decide +kernel
    intro z
    simpa [Polynomial.IsRoot,cubic] using h z

variable {K Γ : Type} [Field K] [Algebra k K]
variable {x : K}

@[simp] theorem cubic_eval (x : K) : aeval x cubic = D x := by
  simp [cubic,D]

theorem D_ne_zero (ht : Transcendental k x) : D x ≠ 0 := by
  rw [← cubic_eval]
  intro he
  apply cubic_irreducible.ne_zero
  apply transcendental_iff_injective.mp ht
  rw [he,map_zero]

theorem exists_cubic_place (ht : Transcendental k x) :
    ∃ W : ValuationSubring K, W.valuation x ≤ 1 ∧ W.valuation (D x) < 1 := by
  let f : k[X] →ₐ[k] K := aeval x
  let A : Subring K := f.toRingHom.range
  let d : A := ⟨D x,cubic,cubic_eval x⟩
  have hu : ¬ IsUnit d := by
    intro hu
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨q,hq⟩ := b.property
    change aeval x q = (b : K) at hq
    have hm : cubic * q = 1 := by
      apply transcendental_iff_injective.mp ht
      rw [map_mul,cubic_eval,hq,map_one]
      exact congrArg (fun z : A => (z : K)) hb
    exact cubic_irreducible.not_isUnit (isUnit_iff_exists_inv.mpr ⟨q,hm⟩)
  have hi : Ideal.span ({d} : Set A) ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hu
  obtain ⟨W,hW,hI⟩ := Ideal.image_subset_nonunits_valuationSubring _ hi
  refine ⟨W,(W.valuation_le_one_iff _).mpr (hW ?_),W.mem_nonunits_iff.mp (hI ?_)⟩
  · exact ⟨X,aeval_X x⟩
  · exact ⟨d,Ideal.subset_span rfl,rfl⟩

variable [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ}

theorem aeval_bound (hx : ν x ≤ 1) (f : k[X]) : ν (aeval x f) ≤ 1 := by
  induction f using Polynomial.induction_on with
  | C a =>
    have h : ∀ z : k, z = 0 ∨ z = 1 := by decide +kernel
    rcases h a with ha | ha <;> simp [ha]
  | add p q h j =>
    rw [map_add]
    exact ν.map_add_le h j
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,map_mul]
    exact (mul_le_of_le_one_right zero_le hx).trans ih

theorem coprime_value (hx : ν x ≤ 1) (hd : ν (D x) < 1)
    {f : k[X]} (h : IsCoprime cubic f) : ν (aeval x f) = 1 := by
  refine le_antisymm (aeval_bound hx _) (le_of_not_gt ?_)
  intro hf
  obtain ⟨p,q,hpq⟩ := h
  have he := congrArg (aeval x) hpq
  simp only [map_add,map_mul,cubic_eval,map_one] at he
  have hlt : ν (aeval x p * D x + aeval x q * aeval x f) < 1 := by
    apply ν.map_add_lt
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (aeval_bound hx _)).trans_lt hd
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (aeval_bound hx _)).trans_lt hf
  rw [he,map_one] at hlt
  exact lt_irrefl _ hlt

theorem polynomial_value (hx : ν x ≤ 1) (hd : ν (D x) < 1) (f : k[X]) (hf : f ≠ 0) :
    ∃ n : ℕ, ν (aeval x f) = ν (D x) ^ n := by
  rcases cubic_irreducible.isCoprime_or_dvd f with h | h
  · exact ⟨0,by rw [pow_zero,coprime_value hx hd h]⟩
  · obtain ⟨g,hfg⟩ := h
    have hg : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hf : cubic * g ≠ 0)
    have hlt : g.natDegree < (cubic * g).natDegree := by
      rw [Polynomial.natDegree_mul cubic_irreducible.ne_zero hg,cubic_degree]
      omega
    obtain ⟨n,hn⟩ := polynomial_value hx hd g hg
    exact ⟨n+1,by rw [hfg,map_mul,cubic_eval,map_mul,hn,pow_succ']⟩
termination_by f.natDegree
decreasing_by rw [hfg]; exact hlt

abbrev rational (x : K) := IntermediateField.adjoin k ({x} : Set K)

theorem rational_value (hx : ν x ≤ 1) (hd : ν (D x) < 1) (hn : D x ≠ 0)
    (b : rational x) (hb : b ≠ 0) :
    ∃ n : ℤ, ν (b : K) = ν (D x) ^ n := by
  obtain ⟨p,q,hpq⟩ := (IntermediateField.mem_adjoin_simple_iff k (b:K)).mp b.property
  have hne : (b:K) ≠ 0 := fun h => hb (Subtype.ext h)
  have hp : p ≠ 0 := by rintro rfl; simp [hpq] at hne
  have hq : q ≠ 0 := by rintro rfl; simp [hpq] at hne
  obtain ⟨m,hm⟩ := polynomial_value hx hd p hp
  obtain ⟨n,hn'⟩ := polynomial_value hx hd q hq
  refine ⟨(m:ℤ)-n,?_⟩
  rw [hpq,map_div₀,hm,hn',zpow_sub₀ (ν.ne_zero_iff.mpr hn),zpow_natCast,zpow_natCast]

end
end UnitDistance.Ihara.Seed
