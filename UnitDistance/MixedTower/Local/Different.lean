module

public import UnitDistance.MixedTower.Local.Herbrand
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.Ramification.HilbertRamification.OrbitPolynomialIdeal
public import Mathlib.RingTheory.DedekindDomain.Different

@[expose] public section

noncomputable section

namespace UnitDistance.MixedTower.Local

open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.HilbertRamification
open ValuationTheory.DiscreteValuationField
open Polynomial IsDiscreteValuationRing


section Ring
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Translation of a conjugate difference into an ideal power. -/
theorem span_sub_eq_pow {a b : R} (hab : a ≠ b) :
    Ideal.span ({a-b} : Set R) = IsLocalRing.maximalIdeal R ^ (addVal R (b-a)).toNat := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton,
    ← addVal_eq_iff_associated, hπ.addVal_pow,
    ENat.natCast_toNat (by rw [ne_eq, addVal_eq_top_iff]; exact sub_ne_zero.mpr hab.symm)]
  rw [← neg_sub b a, AddValuation.map_neg]

theorem span_prod_sub_eq_pow {ι : Type*} (a : R) (f : ι → R) (s : Finset ι)
    (hf : ∀ j ∈ s, a ≠ f j) :
    Ideal.span ({∏ j ∈ s, (a - f j)} : Set R) =
      IsLocalRing.maximalIdeal R ^ (∑ j ∈ s, (addVal R (f j - a)).toNat) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, pow_add, ← Ideal.span_singleton_mul_span_singleton,
      span_sub_eq_pow (hf _ (Finset.mem_insert_self j s)), ih (fun k hk => hf k (by simp [hk]))]

end Ring

section Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] [Fintype Gal(L/K)]

/-- A faithful orbit splits the minimal polynomial and gives a primitive element. -/
theorem orbit_minpoly (z : L) (hz : Function.Injective (fun σ : Gal(L/K) => σ z)) :
    Algebra.adjoin K {z} = ⊤ ∧
    (minpoly K z).map (algebraMap K L) = ∏ σ : Gal(L/K), (X - C (σ z)) := by
  have hd : (∏ σ : Gal(L/K), (X - C (σ z))).natDegree = Module.finrank K L := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hm : (minpoly K z).map (algebraMap K L) = ∏ σ : Gal(L/K), (X - C (σ z)) := by
    apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _)
      ((minpoly.monic (IsIntegral.of_finite K z)).map _)
    · apply fintype_prod_X_sub_C_dvd_of_eval_eq_zero_of_injective_dvf _ hz
      intro σ
      rw [eval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero]
    · rw [hd, natDegree_map]
      exact minpoly.natDegree_le z
  refine ⟨Algebra.adjoin_eq_top_of_primitive_element (IsAlgebraic.of_finite K z) ?_, hm⟩
  rw [Field.primitive_element_iff_minpoly_natDegree_eq]
  rwa [← hm, natDegree_map] at hd

omit [FiniteDimensional K L] [IsGalois K L] in
theorem orbit_derivative [DecidableEq Gal(L/K)] (z : L)
    (hm : (minpoly K z).map (algebraMap K L) = ∏ σ : Gal(L/K), (X - C (σ z))) :
    aeval z (derivative (minpoly K z)) =
      ∏ σ ∈ Finset.univ.erase (1 : Gal(L/K)), (z - σ z) := by
  rw [← eval_map_algebraMap, ← derivative_map, hm,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : Gal(L/K))), derivative_mul]
  simp [eval_prod]

end Polynomial
universe u v w x

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
  {base : DVF.{u,v} K} {target : DVF.{w,x} L}
  [base.valuation.HasExtension target.valuation]
  [FiniteDimensional K L] [IsGalois K L]
  [Algebra.IsSeparable base.residueField target.residueField]
  (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u,v,w,x,x}
    base target)

local instance : Fintype Gal(L/K) := Fintype.ofFinite _


local notation "A" => base.valuationSubring
local notation "B" => target.valuationSubring

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

/-- Hilbert's different formula for a finite Galois extension of discretely
valued fields with unique extension and separable residue extension. -/
theorem different_eq_hilbertSum [Module.IsTorsionFree A B] :
    differentIdeal A B = target.maximalIdeal ^ hilbertSum h := by
  classical
  let : IsIntegralClosure B A L :=
    target_valuationSubring_isIntegralClosure_of_uniqueExtension h
  let : IsFractionRing A K := base.valuationSubring_isFractionRing
  let : IsFractionRing B L := target.valuationSubring_isFractionRing
  let a : B := chosenRamificationGeneratorOfUniqueExtension h
  have ha : Algebra.adjoin A {a} = ⊤ :=
    chosenRamificationGeneratorOfUniqueExtension_adjoin_eq_top h
  let f : Gal(L/K) → B := fun σ => valuationSubringAutOfUniqueExtension h σ a
  have hf : Function.Injective f := valuationSubringAutOfUniqueExtension_generator_injective h ha
  let z : L := algebraMap B L a
  have hz : Function.Injective (fun σ : Gal(L/K) => σ z) := by
    intro σ τ he
    exact hf (Subtype.ext he)
  obtain ⟨hprim, hmap⟩ := orbit_minpoly z hz
  have hdiff := conductor_mul_differentIdeal A K L a hprim
  rw [conductor_eq_top_of_adjoin_eq_top ha, Ideal.top_mul] at hdiff
  have hderiv : aeval a (derivative (minpoly A a)) =
      ∏ σ ∈ Finset.univ.erase (1 : Gal(L/K)), (a - f σ) := by
    apply IsFractionRing.injective B L
    have hp := orbit_derivative z hmap
    have hia : IsIntegral A a := IsIntegralClosure.isIntegral A L a
    unfold z at hp
    rw [minpoly.isIntegrallyClosed_eq_field_fractions K L hia, derivative_map,
      aeval_map_algebraMap, aeval_algebraMap_apply] at hp
    rw [map_prod, hp]
    apply Finset.prod_congr rfl
    intro σ _
    rw [map_sub]
    rfl
  have hne : ∀ j ∈ Finset.univ.erase (1 : Gal(L/K)), a ≠ f j := by
    intro j hj he
    have hid : f 1 = a := valuationSubringAutOfUniqueExtension_one_apply h a
    exact (Finset.mem_erase.mp hj).1 (hf (he.symm.trans hid.symm))
  rw [hdiff, hderiv, span_prod_sub_eq_pow a f _ hne]
  unfold hilbertSum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Gal(L/K))),
    intrinsicRamificationNumberOfUniqueExtension_one, ENat.toNat_top, zero_add]
  rfl

/-- The bounds on upper groups give the required divisibility of the
different, with exponents measured in the top valuation. -/
theorem different_bound [Module.IsTorsionFree A B] {Q : Bool} (b : Bounds h Q) :
    target.maximalIdeal ^ (if Q then 4454 else 1102 : ℕ) ≤ differentIdeal A B := by
  rw [different_eq_hilbertSum h]
  exact Ideal.pow_le_pow_right (hilbertSum_bound h b)

end UnitDistance.MixedTower.Local

