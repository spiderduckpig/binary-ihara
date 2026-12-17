module

public import UnitDistance.BinaryTower.DegreeBridge
public import UnitDistance.BinaryTower.ModelLift

@[expose] public section

/-! The mixed-characteristic lower groups map into the original lower
groups. The full range of relevant indices fits within four digits. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
set_option autoImplicit false
set_option maxHeartbeats 1090000
noncomputable section

open ValuationTheory.DiscreteValuationField ValuedExtension
open RamificationTheory.HilbertRamification.Higher

variable {K E L N : Type} [Field K] [Field E] [Field L] [Field N]
    [Algebra K E] [Algebra L N]
    (B : CompleteDVF.{0,0} K) (T : CompleteDVF.{0,0} E)
    (D : CompleteDVF.{0,0} L) (W : CompleteDVF.{0,0} N)
    [B.valuation.HasExtension T.valuation] [D.valuation.HasExtension W.valuation]
    [FiniteDimensional K E] [FiniteDimensional L N]
    [IsGalois K E] [IsGalois L N]

local notation "e₀" => ramificationIndex B.toDVF T.toDVF
local notation "f₀" => residueDegree B.toDVF T.toDVF
local notation "e₁" => ramificationIndex D.toDVF W.toDVF
local notation "f₁" => residueDegree D.toDVF W.toDVF
local notation "m₁" => 4*e₁
local notation "A₀" => B.valuationSubring
local notation "O₀" => T.valuationSubring
local notation "A₁" => D.valuationSubring
local notation "O₁" => W.valuationSubring
open UnitDistance.MixedTower.Local
variable [Algebra.IsSeparable B.residueField T.residueField]
    [Algebra.IsSeparable D.residueField W.residueField]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      B.toDVF T.toDVF)
    (k : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      D.toDVF W.toDVF)
local notation "a₀" => valuationSubringAutOfUniqueExtension h
local notation "a₁" => valuationSubringAutOfUniqueExtension k
local notation "D₀" => lowerRamificationGroup h
local notation "D₁" => lowerRamificationGroup k
local notation "U₀" => upperRamificationGroupOfUniqueExtension h
local notation "U₁" => upperRamificationGroupOfUniqueExtension k
local notation "ψ₀" => inverseHerbrandFunctionOfUniqueExtension h
local notation "ψ₁" => inverseHerbrandFunctionOfUniqueExtension k

theorem capped_digits {z : ℝ} (hz : z < 2)
    (hc : ∀ t, z < t → U₀ t = ⊥) : realRamificationExponent (ψ₀ 2) ≤ 4*e₀ := by
  have hh := hilbertSum_of_after_bot h (by norm_num : (0:ℝ) ≤ 2)
    (fun t ht => hc t (hz.trans ht))
  rw [← index_inertia B T h] at hh
  rw [realRamificationExponent,Int.toNat_le,Int.ceil_le]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) (hilbertSum h),Nat.cast_nonneg (α:=ℝ) e₀]

theorem moved_digit {φ : O₀ →+* CutRing O₁ m₁} (ht : MapsTime φ e₁ e₁)
    {j : Gal(N/L) →* Gal(E/K)}
    (ha : ∀ g a, through m₁ (a₁ g) (φ a) = φ (a₀ (j g) a))
    (s : ℝ) (hs : realRamificationExponent s ≤ m₁) {g : Gal(N/L)}
    (hg : g ∈ D₁ s) : j g ∈ D₀ s := by
  let n := realRamificationExponent s
  have hd := index_pos D W
  intro a
  change a₀ (j g) a - a ∈ (IsLocalRing.maximalIdeal O₀)^n
  rw [← red_eq_zero,← preserves_digits φ ht hd (by omega) hs,map_sub,← ha]
  obtain ⟨b,hb⟩ := red_surj _ (φ a)
  rw [← hb,through_red,← map_sub,drop_red,red_eq_zero]
  exact hg b

theorem moved_lower {z : ℝ} (hz : z < 2) (hc : ∀ t, z < t → U₀ t = ⊥)
    {φ : O₀ →+* CutRing O₁ m₁} (ht : MapsTime φ e₁ e₁) (he : e₀ = e₁)
    {j : Gal(N/L) →* Gal(E/K)}
    (ha : ∀ g a, through m₁ (a₁ g) (φ a) = φ (a₀ (j g) a))
    (s : ℝ) {g : Gal(N/L)} (hg : g ∈ D₁ s) : j g ∈ D₀ s := by
  have hd := capped_digits B T h hz hc
  rw [he] at hd
  rcases le_total s (ψ₀ 2) with hs|hs
  · exact moved_digit B T D W h k ht ha s ((realRamificationExponent_mono hs).trans hd) hg
  have hu : j g ∈ U₀ 2 := moved_digit B T D W h k ht ha _ hd
    (lowerRamificationGroup_antitone k hs hg)
  rw [hc _ hz,Subgroup.mem_bot] at hu
  rw [hu]
  exact Subgroup.one_mem _

end
end UnitDistance.BinaryTower.Ramification.Compare
