module

public import UnitDistance.BinaryTower.FrobProduct

@[expose] public section

/-! Convert bounds on the finite ramification numbers to vanishing of
the upper groups. The unramified case is included. -/
namespace UnitDistance.BinaryTower.Ramification.Local
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.HilbertRamification
open ValuationTheory.DiscreteValuationField IsDiscreteValuationRing
open Slope Slope.Coordinates Slope.Hasse
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section

variable {K E : Type} [Field K] [Field E] [Algebra K E]
    {base : DVF.{0,0} K} {target : DVF.{0,0} E}
    [base.valuation.HasExtension target.valuation]
    [FiniteDimensional K E] [IsGalois K E]
    [Algebra.IsSeparable base.residueField target.residueField]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      base target)

local instance : Fintype Gal(E/K) := Fintype.ofFinite _
local notation "O" => target.valuationSubring
local notation "A" => base.valuationSubring
local notation "G" => Gal(E/K)
local notation "I₀" => lowerRamificationGroup h 0
local notation "D₀" => localDepth target
local notation "a₀" => chosenRamificationGeneratorOfUniqueExtension h
local notation "g₀" => valuationSubringAutOfUniqueExtension h
local notation "i₀" => intrinsicRamificationNumberOfUniqueExtension h

open UnitDistance.MixedTower.Local
local notation "ψ" => inverseHerbrandFunctionOfUniqueExtension h
local notation "U" => upperRamificationGroupOfUniqueExtension h

theorem finite_number {σ : G} (hσ : σ ≠ 1) : i₀ σ = ((i₀ σ).toNat : ℕ∞) :=
  (ENat.natCast_toNat (show i₀ σ ≠ ⊤ from mt addVal_eq_top_iff.mp (disp_ne h hσ))).symm

theorem lower_mem_num {s : ℝ} {σ : G} (hσ : σ ≠ 1) (hm : σ ∈ lowerRamificationGroup h s) :
    s+1 ≤ ((i₀ σ).toNat:ℝ) := by
  have hv := (mem_lowerRamificationGroup_iff h s σ).mp hm a₀
  have he : (realRamificationExponent s : ℕ∞) ≤ i₀ σ :=
    (mem_maximalIdeal_pow_iff_addVal_ge _ _).mp hv
  rw [finite_number h hσ,ENat.natCast_le_natCast] at he
  have hh : ⌈s+1⌉ ≤ ((i₀ σ).toNat : ℤ) := Int.toNat_le.mp he
  exact Int.ceil_le.mp hh

theorem upper_sum {t : ℝ} (ht : 0 ≤ t) {σ : G} (hσ : σ ≠ 1) (hm : σ ∈ U t) :
    (Nat.card I₀:ℝ) * (t+1) ≤
      (∑ τ ∈ univ.erase (1:G), ((i₀ τ).toNat:ℝ)) + ((i₀ σ).toNat:ℝ) := by
  rw [← sum_truncate_psi h ht,← add_sum_erase _ _ (mem_univ (1:G)),add_comm]
  apply add_le_add
  · apply sum_le_sum
    intro τ hτ
    have hh := finite_number h (mem_erase.mp hτ).1
    rw [hh,truncateENatAtDVF_coe]
    exact min_le_left _ _
  · simpa using lower_mem_num h (s:=ψ t) hσ hm

theorem upper_at {Z : Cut}
    (hl : 1 < Nat.card I₀ → ∀ σ : G, σ ≠ 1 →
      Z.b * ((∑ τ ∈ univ.erase (1:G), (i₀ τ).toNat) + (i₀ σ).toNat) ≤
        Nat.card I₀ * Z.b + Nat.card I₀ * Z.a)
    {t : ℝ} (ht : (Z.a:ℝ)/Z.b < t) : U t = ⊥ := by
  apply eq_bot_iff.mpr
  intro σ hσ
  rw [Subgroup.mem_bot]
  by_contra hs
  have ht₀ := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans ht.le
  have hm : σ ∈ I₀ := lowerRamificationGroup_antitone h (psi_nonneg h ht₀) hσ
  letI : Nontrivial I₀ := ⟨⟨σ,hm⟩,1,fun he => hs (congrArg Subtype.val he)⟩
  have hp : 1 < Nat.card I₀ := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hw : (0:ℝ) < Nat.card I₀ := by exact_mod_cast Nat.card_pos (α:=I₀)
  have hb : (0:ℝ) < Z.b := by exact_mod_cast Z.den
  have hk := mul_le_mul_of_nonneg_left (upper_sum h ht₀ hs hσ) hb.le
  have hu : (Z.b:ℝ) * ((∑ τ ∈ univ.erase (1:G), ((i₀ τ).toNat:ℝ)) + (i₀ σ).toNat) ≤
      (Nat.card I₀:ℝ)*Z.b + (Nat.card I₀:ℝ)*Z.a := by exact_mod_cast hl hp σ hs
  have hh := mul_lt_mul_of_pos_left ((div_lt_iff₀ hb).mp ht) hw
  linarith [hk.trans hu]

end
end UnitDistance.BinaryTower.Ramification.Local
