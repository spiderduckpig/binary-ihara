module

public import UnitDistance.BinaryTower.CutRing

@[expose] public section

/-! Upper level two over an absolutely unramified dyadic field
fixes every square root of a unit. Adjoining coefficients from a
finite unramified extension preserves the conclusion. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section


open UnitDistance.MixedTower.Local
open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField
open scoped ValuativeRel
open Finset
open ValuationTheory.DiscreteValuationField

open IsDiscreteValuationRing
open ValuationTheory.DiscreteValuationField.ValuedExtension
open LocalFieldTheory.DiscreteValuationField.ValuedExtension

section
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    (B : CompleteDVF.{0,0} K) (T : CompleteDVF.{0,0} L)
    [B.valuation.HasExtension T.valuation] [FiniteDimensional K L] [IsGalois K L]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      B.toDVF T.toDVF)
local notation "A" => B.valuationSubring
local notation "O" => T.valuationSubring
local notation "e" => ramificationIndex B.toDVF T.toDVF
local notation "g" => valuationSubringAutOfUniqueExtension h
local notation "D" => lowerRamificationGroup h

theorem two_lower :
    upperRamificationGroupOfUniqueExtension h 2 ≤ D 2 := by
  let F := lowerRamificationFiltrationOfUniqueExtension h
  have he (n : ℕ) : F.herbrandSlope n ≤ 1 := by
    unfold AntitoneNormalSubgroupFiltration.herbrandSlope
    rw [div_le_iff₀ (by exact_mod_cast (Nat.card_pos (α:=F.lower 0))),one_mul]
    have hh : F.lower (n+1) ≤ F.lower 0 :=
      lowerRamificationGroup_antitone h (Nat.cast_le.mpr (Nat.zero_le _))
    exact_mod_cast Subgroup.card_le_of_le hh
  have hh : herbrandFunctionOfUniqueExtension h 2 ≤ 2 := by
    change F.herbrandFunction 2 ≤ 2
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,F.herbrandFunction_nat]
    unfold AntitoneNormalSubgroupFiltration.herbrandValueNat
    exact (sum_le_sum (s:=range 2) (fun n _ => he n)).trans (by simp)
  have hp := (inverseHerbrandFunctionOfUniqueExtension_strictMono h).monotone hh
  rw [inverseHerbrandFunctionOfUniqueExtension_eta] at hp
  exact lowerRamificationGroup_antitone h hp

theorem fix_small (hp : Irreducible (2:A)) (hd : Module.finrank K L ≤ 2)
    {u : A} (hu : IsUnit u) {r : L} (hr : r^2 = algebraMap K L (u:K))
    {σ : Gal(L/K)} (hσ : σ ∈ upperRamificationGroupOfUniqueExtension h 2) :
    σ r = r := by
  have hle : T.valuation r ≤ 1 := by
    by_contra! hn
    have hgt := one_lt_pow₀ hn (by decide : (2:ℕ) ≠ 0)
    rw [← map_pow,hr] at hgt
    exact hgt.not_ge (show T.valuation _ ≤ 1 from (algebraMap A O u).property)
  let a : O := ⟨r,hle⟩
  have ha : a^2 = algebraMap A O u := Subtype.ext hr
  have hsq : (g σ a)^2 = a^2 := by rw [← map_pow,ha]; exact Subtype.ext (σ.commutes (u:K))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hx|hx
  · exact congrArg Subtype.val hx
  have hx' : σ ∈ D ((2:ℕ):ℝ) := by
    rw [show ((2:ℕ):ℝ) = 2 by norm_num]
    exact two_lower B T h hσ
  rw [mem_lowerRamificationGroup_nat_iff] at hx'
  have hy := hx' a
  rw [hx,show -a-a = -(2*a) by ring,Ideal.neg_mem_iff] at hy
  have hunit : IsUnit a := by
    have hs : IsUnit (a*a) := by rw [← sq,ha]; exact hu.map _
    exact isUnit_of_mul_isUnit_left hs
  have hh := addVal_integerMap_eq_ramificationIndex_of_irreducible B T hp
  change addVal O (algebraMap A O 2) = (e:ℕ∞) at hh
  rw [map_ofNat] at hh
  have he : e ≤ 2 := (ramificationIndex_le_degree_of_finite_separable B T).trans hd
  have hval : (↑(2+1:ℕ):ℕ∞) ≤ addVal O (2*a) :=
    (mem_maximalIdeal_pow_iff_addVal_ge _ _).mp hy
  rw [addVal_mul,hh,addVal_eq_zero_iff.mpr hunit,add_zero,ENat.natCast_le_natCast] at hval
  omega

end

open Polynomial IntermediateField

section
variable (K M : Type) [Field K] [Field M] [Algebra K M]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FiniteDimensional K M] [IsGalois K M] [CharZero K]

theorem fix_square (hp : Irreducible (2:(localCompleteDVF K).valuationSubring))
    {u : (localCompleteDVF K).valuationSubring} (hu : IsUnit u)
    {r : M} (hr : r^2 = algebraMap K M (u:K))
    {σ : Gal(M/K)} (hσ : σ ∈ localUpperRamificationGroup K M 2) :
    σ r = r := by
  let L := IntermediateField.adjoin K ({r} : Set M)
  let y : L := ⟨r,IntermediateField.mem_adjoin_simple_self K r⟩
  have hi := (Algebra.IsAlgebraic.isAlgebraic (R:=K) r).isIntegral
  let : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hi
  have hd : Module.finrank K L ≤ 2 := by
    let p := X^2 - C (u:K)
    have hp' : p.natDegree = 2 := by rw [natDegree_sub_C,natDegree_X_pow]
    have he : aeval r p = 0 := by
      simp only [p,map_sub,map_pow,aeval_X,aeval_C,hr,sub_self]
    change Module.finrank K (IntermediateField.adjoin K {r}) ≤ 2
    rw [IntermediateField.adjoin.finrank hi,← hp']
    exact natDegree_le_of_dvd (minpoly.dvd K r he) (ne_zero_of_natDegree_gt (show 0 < p.natDegree by rw [hp']; decide))
  have hm := Module.finrank_pos (R:=K) (M:=L)
  by_cases hone : Module.finrank K L = 1
  · obtain ⟨a,ha⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hone).2 y
    have he : algebraMap K M a = r := congrArg Subtype.val ha
    rw [← he,σ.commutes]
  let : Algebra.IsQuadraticExtension K L := {finrank_eq_two' := by omega}
  have hx : res K L M σ ∈ localUpperRamificationGroup K L 2 := by
    rw [← upper_restrict K L M 2]
    exact ⟨σ,hσ,rfl⟩
  have hy : y^2 = algebraMap K L (u:K) := Subtype.ext hr
  have hh := fix_small (localCompleteDVF K) (chosenLocalExtensionCompleteDVF K L)
    (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K L) hp hd hu hy hx
  exact (σ.restrictNormal_commutes L y).symm.trans (congrArg (algebraMap L M) hh)

end

variable (K L E : Type) [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [FiniteDimensional K L] [FiniteDimensional K E] [FiniteDimensional L E]
    [IsGalois K L] [IsGalois K E] [IsGalois L E]

local notation "hK" => chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K E
local notation "hL" => chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension L E
local notation "U₁" => localUpperRamificationGroup K E
local notation "U₂" => localUpperRamificationGroup L E
local notation "D₁" => localLowerRamificationGroup K E
local notation "D₂" => localLowerRamificationGroup L E


theorem fix_unramified [CharZero L] (h0 : localUpperRamificationGroup K L 0 = ⊥)
    (hp : Irreducible (2:(localCompleteDVF L).valuationSubring))
    {u : (localCompleteDVF L).valuationSubring} (hu : IsUnit u)
    {r : E} (hr : r^2 = algebraMap L E (u:L))
    {σ : Gal(E/K)} (hσ : σ ∈ U₁ 2) : σ r = r := by
  rw [← upper_unramified K L E h0 (by norm_num : (0:ℝ) ≤ 2)] at hσ
  obtain ⟨g,hg,rfl⟩ := hσ
  exact fix_square L E hp hu hr hg

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
