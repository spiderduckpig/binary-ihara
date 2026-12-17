module

public import UnitDistance.BinaryTower.DescentFields
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.LocalField.DiscreteValuationField.RamificationAddVal
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.LocalField.DiscreteValuationField.RamificationInvariants

@[expose] public section

/-! A square root of a base uniformizer doubles the absolute
ramification index without changing the residue field. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open UnitDistance.MixedTower.Local
open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField
open scoped ValuativeRel
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1320000
noncomputable section

open ValuationTheory.DiscreteValuationField IsDiscreteValuationRing
open ValuationTheory.DiscreteValuationField.ValuedExtension
open LocalFieldTheory.DiscreteValuationField.ValuedExtension

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    (B : CompleteDVF.{0,0} K) (T : CompleteDVF.{0,0} L)
    [B.valuation.HasExtension T.valuation]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]

local notation "A" => B.valuationSubring
local notation "O" => T.valuationSubring
local notation "𝔪" => T.maximalIdeal
local notation "e₀" => ramificationIndex B.toDVF T.toDVF
local notation "f₀" => residueDegree B.toDVF T.toDVF


def Deep (k : ℕ) : Prop :=
  Nat.card B.residueField = 64 ∧ (2:A) ∈ B.maximalIdeal^k

theorem degree_formula : Module.finrank K L = e₀ * f₀ := by
  let : IsScalarTower A O L :=
    ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_isScalarTower_of_hasExtension
      B.valuation T.valuation
  exact degree_eq_ramificationIndex_mul_residueDegree_of_finite_separable B T

omit [FiniteDimensional K L] [Algebra.IsSeparable K L] in
theorem residue_rank : f₀ = Module.finrank B.residueField T.residueField :=
  residueDegree_eq_finrank_quotient B T

omit [FiniteDimensional K L] [Algebra.IsSeparable K L] in
theorem residue_onto (h : f₀ = 1) :
    Function.Bijective (algebraMap B.residueField T.residueField) :=
  Algebra.finrank_eq_one_iff_bijective_algebraMap.mp ((residue_rank B T).symm.trans h)

theorem order_one {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {x : R} (h : addVal R x = 1) : Irreducible x := by
  obtain ⟨a,ha⟩ := exists_irreducible R
  exact ((addVal_eq_iff_associated a x).mp ((addVal_uniformizer ha).trans h.symm)).irreducible ha

omit [FiniteDimensional K L] [Algebra.IsSeparable K L] in
theorem integral_root {t : A} {x : L} (hx : x^2 = algebraMap K L (t : K)) :
    ∃ u : O, u^2 = algebraMap A O t := by
  have hle : T.valuation x ≤ 1 := by
    by_contra! hn
    have hgt := one_lt_pow₀ hn (by decide : (2:ℕ) ≠ 0)
    rw [← map_pow,hx] at hgt
    exact hgt.not_ge (show T.valuation _ ≤ 1 from (algebraMap A O t).property)
  exact ⟨⟨x,hle⟩,Subtype.ext hx⟩

theorem quadratic_index {t : A} (ht : Irreducible t) {u : O}
    (hu : u^2 = algebraMap A O t) (hn : Module.finrank K L ≤ 2) :
    e₀ = 2 ∧ f₀ = 1 ∧ Module.finrank K L = 2 ∧ Irreducible u := by
  have hd := degree_formula B T
  have hp := Module.finrank_pos (R:=K) (M:=L)
  have he := addVal_integerMap_eq_ramificationIndex_of_irreducible B T ht
  change addVal O (algebraMap A O t) = _ at he
  rw [← hu,addVal_pow,two_smul] at he
  have hne : addVal O u ≠ ⊤ := by
    intro h
    rw [h,top_add] at he
    exact ENat.natCast_ne_top _ he.symm
  obtain ⟨r,hr⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hr] at he
  have ha : r+r = e₀ := by exact_mod_cast he
  have hpos : 0 < e₀ * f₀ := hd ▸ hp
  have hbound : e₀ ≤ e₀ * f₀ := Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hpos)
  have hb : r = 1 := by
    have := Nat.pos_of_mul_pos_right hpos
    omega
  have htwo : e₀ = 2 := by omega
  rw [htwo] at hd
  refine ⟨htwo,by omega,by omega,order_one ?_⟩
  rw [← hr,hb,Nat.cast_one]

omit [FiniteDimensional K L] [Algebra.IsSeparable K L] in
theorem deeper {k : ℕ} (h : Deep B k) (he : e₀ = 2) (hf : f₀ = 1) :
    Deep T (2*k) := by
  refine ⟨(Nat.card_congr (Equiv.ofBijective _ (residue_onto B T hf))).symm.trans h.1,?_⟩
  have hv := (mem_maximalIdeal_pow_iff_addVal_ge (2:A) k).mp h.2
  rw [mem_maximalIdeal_pow_iff_addVal_ge,← map_ofNat (integerMap B.toDVF T.toDVF) 2,
    addVal_integerMap_eq_ramificationIndex_nsmul,he,nsmul_eq_mul,Nat.cast_mul]
  exact mul_le_mul_right hv _

end
end UnitDistance.BinaryTower.Ramification.Compare
