module

public import UnitDistance.BinaryTower.RootStep

@[expose] public section

/-! In residue characteristic two, the quadratic layer obtained by
adjoining the square root of a uniformizer has full upper group at 2.
Use three digits of the uniformizer expansion. -/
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

variable (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
    B.toDVF T.toDVF)
local notation "g" => valuationSubringAutOfUniqueExtension h
local notation "D" => lowerRamificationGroup h

omit [FiniteDimensional K L] [Algebra.IsSeparable K L] in
theorem fixed_integer (σ : Gal(L/K)) (a : A) :
    g σ (algebraMap A O a) = algebraMap A O a := Subtype.ext (σ.commutes (a:K))

omit [FiniteDimensional K L] [Algebra.IsSeparable K L] in
theorem residue_digit (hf : f₀ = 1) {u : O} (hi : Irreducible u) (a : O) :
    ∃ c : A, ∃ b : O, a = algebraMap A O c + u*b := by
  obtain ⟨z,hz⟩ := (residue_onto B T hf).2 (T.toDVF.residueMap a)
  obtain ⟨c,rfl⟩ := B.toDVF.residue_surjective z
  have he : T.toDVF.residueMap (algebraMap A O c) = T.toDVF.residueMap a := hz
  have hd : a - algebraMap A O c ∈ 𝔪 := by
    rw [← T.toDVF.residue_eq_zero_iff,map_sub,he,sub_self]
  rw [show 𝔪 = _ from hi.maximalIdeal_eq,Ideal.mem_span_singleton] at hd
  obtain ⟨b,hb⟩ := hd
  exact ⟨c,b,sub_eq_iff_eq_add'.mp hb⟩

omit [FiniteDimensional K L] [Algebra.IsSeparable K L] in
theorem fixed_digits (σ : Gal(L/K)) (hf : f₀ = 1) {u : O} (hi : Irreducible u)
    (hu : g σ u - u ∈ 𝔪^3) (n : ℕ) (hn : n ≤ 3) (a : O) :
    g σ a - a ∈ 𝔪^n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    obtain ⟨c,b,rfl⟩ := residue_digit B T hf hi a
    rw [map_add,map_mul,fixed_integer,add_sub_add_left_eq_sub,
      show g σ u*g σ b - u*b = (g σ u-u)*g σ b+u*(g σ b-b) by ring]
    apply Ideal.add_mem
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hn hu)
    rw [pow_succ']
    apply Ideal.mul_mem_mul _ (ih (by omega) b)
    rw [show 𝔪 = _ from hi.maximalIdeal_eq,Ideal.mem_span_singleton]

theorem full_lower {t : A} (ht : Irreducible t) {x : L}
    (hx : x^2 = algebraMap K L (t : K)) (hn : Module.finrank K L ≤ 2)
    {k : ℕ} (hk : 0 < k) (hd : Deep B k) : D 2 = ⊤ := by
  obtain ⟨u,hu⟩ := integral_root B T hx
  obtain ⟨he,hf,_,hi⟩ := quadratic_index B T ht hu hn
  have htwo : (2:O) ∈ 𝔪^2 := Ideal.pow_le_pow_right (show 2 ≤ 2*k by omega)
    (deeper B T hd he hf).2
  apply top_unique
  intro σ _
  have hs : (g σ u)^2 = u^2 := by rw [← map_pow,hu,fixed_integer]
  have hfix : g σ u-u ∈ 𝔪^3 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hh|hh
    · rw [hh,sub_self]; exact Ideal.zero_mem _
    rw [hh,show -u-u = -(2*u) by ring,show (3:ℕ) = 2+1 from rfl,pow_succ]
    apply (𝔪^2 * 𝔪).neg_mem
    exact Ideal.mul_mem_mul htwo (show u ∈ 𝔪 by
      rw [show 𝔪 = _ from hi.maximalIdeal_eq,Ideal.mem_span_singleton])
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,mem_lowerRamificationGroup_nat_iff]
  exact fixed_digits B T h σ hf hi hfix 3 le_rfl

omit [Algebra.IsSeparable K L] in
theorem full_upper (hD : D 2 = ⊤) :
    upperRamificationGroupOfUniqueExtension h 2 = ⊤ := by
  let F := lowerRamificationFiltrationOfUniqueExtension h
  have ht (n : ℕ) (hn : n ≤ 2) : F.lower n = ⊤ :=
    top_unique (hD ▸ lowerRamificationGroup_antitone h (show (n:ℝ) ≤ 2 by exact_mod_cast hn))
  have he (n : ℕ) (hn : n < 2) : F.herbrandSlope n = 1 := by
    unfold AntitoneNormalSubgroupFiltration.herbrandSlope
    rw [ht _ hn,ht _ (by decide),div_self]
    exact_mod_cast (Nat.card_pos (α:=(⊤ : Subgroup Gal(L/K)))).ne'
  have hh : herbrandFunctionOfUniqueExtension h 2 = 2 := by
    change F.herbrandFunction 2 = 2
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,F.herbrandFunction_nat]
    unfold AntitoneNormalSubgroupFiltration.herbrandValueNat
    rw [sum_congr rfl (fun n hn => he n (mem_range.mp hn))]
    simp
  have hp := inverseHerbrandFunctionOfUniqueExtension_eta h 2
  rw [hh] at hp
  change D (inverseHerbrandFunctionOfUniqueExtension h 2) = ⊤
  rwa [hp]

end
end UnitDistance.BinaryTower.Ramification.Compare
