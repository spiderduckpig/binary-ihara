module

public import UnitDistance.BinaryTower.MovedLower

@[expose] public section

/-! Compare upper filtrations using the two inertia orders and the
ordinary Herbrand functions. This only needs inclusion on the lower
groups. -/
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

theorem moved_psi (he : e₀ = e₁)
    {j : Gal(N/L) →* Gal(E/K)} (hj : Function.Injective j)
    (hl : ∀ (s : ℝ) {g}, g ∈ D₁ s → j g ∈ D₀ s)
    {t : ℝ} (ht : 0 ≤ t) : ψ₀ t ≤ ψ₁ t := by
  have hcard (s : ℝ) : Nat.card (D₁ s) ≤ Nat.card (D₀ s) := by
    have hm : (D₁ s).map j ≤ D₀ s := by
      rintro x ⟨a,ha,rfl⟩
      exact hl s ha
    have hle := Subgroup.card_le_of_le hm
    rwa [Subgroup.card_map_of_injective hj] at hle
  have hratio (s : ℝ) :
      Nat.card (D₁ s) * Nat.card (D₀ 0) ≤ Nat.card (D₀ s) * Nat.card (D₁ 0) := by
    rw [← index_inertia B T h,← index_inertia D W k,he]
    exact Nat.mul_le_mul_right _ (hcard _)
  have hh := herbrand_compare (lowerRamificationFiltrationOfUniqueExtension k)
    (lowerRamificationFiltrationOfUniqueExtension h)
    (fun n => by simp only [lowerRamificationFiltrationOfUniqueExtension_lower,Nat.cast_zero]
                 exact hratio n) (psi_nonneg h ht)
  apply (herbrandFunctionOfUniqueExtension_strictMono k).le_iff_le.mp
  rw [herbrandFunctionOfUniqueExtension_psi]
  exact hh.trans_eq (herbrandFunctionOfUniqueExtension_psi h t)

theorem moved_upper (hb : Nat.card B.residueField = 64) (hd : Nat.card D.residueField = 64)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z < 2) (hc : ∀ t, z < t → U₀ t = ⊥)
    {φ : O₀ →+* CutRing O₁ m₁} (ht : MapsTime φ e₀ e₁)
    {j : Gal(N/L) →* Gal(E/K)} (hj : Function.Injective j)
    (ha : ∀ g a, through m₁ (a₁ g) (φ a) = φ (a₀ (j g) a)) :
    Function.Surjective j ∧ ∀ t, z < t → ∀ g ∈ U₁ t, j g = 1 := by
  obtain ⟨he,hs⟩ := bridge B T D W hb hd ht hj
  rw [he] at ht
  have hl := moved_lower B T D W h k hz' hc ht he ha
  refine ⟨hs,?_⟩
  intro t ht' g hg
  have hm : j g ∈ U₀ t := lowerRamificationGroup_antitone h
    (moved_psi B T D W h k he hj hl (hz.trans ht'.le)) (hl _ hg)
  rwa [hc t ht',Subgroup.mem_bot] at hm

end
end UnitDistance.BinaryTower.Ramification.Compare
