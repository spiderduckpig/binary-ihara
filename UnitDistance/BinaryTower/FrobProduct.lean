module

public import UnitDistance.BinaryTower.LaurentDVR
public import UnitDistance.BinaryTower.MonogenicFrob

@[expose] public section

/-! Evaluate the orbit product at a Frobenius translate of the generator.
Exactly the elements of inertia contribute, each with order one. -/
namespace UnitDistance.BinaryTower.Ramification.Local
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.HilbertRamification
open ValuationTheory.DiscreteValuationField IsDiscreteValuationRing
open Slope Slope.Coordinates Slope.Hasse
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 610000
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

def values (σ : G) : E := σ (a₀ : E)

theorem values_one : values h 1 = (a₀ : E) := rfl

theorem values_int (σ : G) : (localDepth target).Over 0 (values h σ) :=
  local_nonneg (target:=target) (g₀ σ a₀)

theorem values_injective : Function.Injective (values h) := by
  intro σ τ he
  exact valuationSubringAutOfUniqueExtension_generator_injective h
    (chosenRamificationGeneratorOfUniqueExtension_adjoin_eq_top h) (Subtype.ext he)

theorem disp_ne {σ : G} (hσ : σ ≠ 1) : g₀ σ a₀ - a₀ ≠ 0 := by
  intro he
  apply hσ
  exact values_injective h (congrArg Subtype.val (sub_eq_zero.mp he))

theorem disp_number {σ : G} (hσ : σ ≠ 1) :
    (localDepth target).At ((i₀ σ).toNat : ℤ) (values h 1 - values h σ) := by
  have he : (localDepth target).At ((i₀ σ).toNat : ℤ) (values h σ - values h 1) :=
    local_at (target:=target) (disp_ne h hσ)
  simpa only [neg_sub] using he.neg

theorem inertia_iff (σ : G) :
    σ ∈ I₀ ↔ (localDepth target).Over 1 (values h 1 - values h σ) := by
  by_cases hσ : σ = 1
  · subst σ; rw [sub_self]; exact iff_of_true (Subgroup.one_mem _) ((localDepth target).zero _)
  have hg := disp_number h hσ
  have he := mem_lowerRamificationGroup_nat_iff_intrinsicRamificationNumberOfUniqueExtension_ge h 0 σ
  rw [Nat.cast_zero] at he
  have hn : i₀ σ ≠ ⊤ := mt addVal_eq_top_iff.mp (disp_ne h hσ)
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp hn
  rw [← hn,ENat.toNat_natCast] at hg
  rw [he,← hn,ENat.natCast_le_natCast]
  unfold Depth.Over
  rw [hg.2]
  constructor
  · intro hle _; omega
  · intro hle; have := hle hg.1; omega

variable [CharP E 2]

theorem frob_unit {n : ℕ} (hn : 0 < n) (hf : ∀ x : target.residueField, x^(2^n) = x)
    (he : 1 < Nat.card I₀) (σ : G) :
    (localDepth target).At 1 (values h σ ^ (2^n) - values h σ) := by
  let w := g₀ σ a₀
  have hh : addVal O (w^(2^n) - w) = 1 := by
    unfold w
    rw [← map_pow,← map_sub,addVal_ringEquiv]
    exact frob_generator h hn hf he (chosenRamificationGeneratorOfUniqueExtension_adjoin_eq_top h)
  have hu : w^(2^n) - w ≠ 0 := by
    intro hb; rw [hb,addVal_zero] at hh; simp at hh
  have hv := local_at (target:=target) hu
  simp only [Depth.ord,hh,ENat.toNat_one,Nat.cast_one] at hv
  exact hv

theorem frob_factor {n : ℕ} (hn : 0 < n) (hf : ∀ x : target.residueField, x^(2^n) = x)
    (he : 1 < Nat.card I₀) (σ : G) :
    (localDepth target).At (if σ ∈ I₀ then 1 else 0) (values h 1 ^ (2^n) - values h σ) := by
  by_cases hs : σ ∈ I₀
  · rw [ite_eq_left hs]
    have hd := ((inertia_iff h σ).mp hs).pow (2^n)
    rw [sub_pow_char_pow (p:=2),mul_one] at hd
    have hv : (2:ℤ) ≤ ↑(2^n : ℕ) := by
      have : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) hn.ne'
      exact_mod_cast (show 2 ≤ 2^n by omega)
    have hu := (frob_unit h hn hf he σ).add (hd.weaken (by omega))
    rw [add_comm,sub_add_sub_cancel] at hu
    exact hu
  rw [ite_eq_right hs]
  have hg := (values_int h 1).sub (values_int h σ)
  have hu := Depth.exact_iff.mpr (And.intro hg (show ¬(localDepth target).Over (0+1) (values h 1 - values h σ) by
    rw [zero_add,← inertia_iff]; exact hs))
  have ht := hu.add ((frob_unit h hn hf he 1).over.weaken (by omega))
  rwa [add_comm,sub_add_sub_cancel] at ht

theorem frob_product {n : ℕ} (hn : 0 < n) (hf : ∀ x : target.residueField, x^(2^n) = x)
    (he : 1 < Nat.card I₀) :
    (localDepth target).At (Nat.card I₀ : ℤ) (∏ σ : G, (values h 1 ^ (2^n) - values h σ)) := by
  have hp := Depth.at_prod (s:=univ) (fun σ _ => frob_factor h hn hf he σ)
  have ht : (∑ σ : G, if σ ∈ I₀ then (1:ℤ) else 0) = ↑(Nat.card I₀) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hh : (univ.filter (fun σ : G => σ ∈ I₀)).card = Nat.card I₀ := by
      simpa [Nat.card_eq_fintype_card] using
        (Fintype.card_subtype (fun σ : G => σ ∈ I₀)).symm
    rw [hh]
  rwa [ht] at hp

end
end UnitDistance.BinaryTower.Ramification.Local
