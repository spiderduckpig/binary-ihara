module

public import UnitDistance.BinaryTower.DescentGroup

@[expose] public section

/-! Upper ramification can only get deeper on passage from a relative
Galois extension to an absolute one. The proof uses the ratio of
orders of the integral lower groups. -/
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

theorem herbrand_compare {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (F : AntitoneNormalSubgroupFiltration G) (B : AntitoneNormalSubgroupFiltration H)
    (hc : ∀ n, Nat.card (F.lower n) * Nat.card (B.lower 0) ≤
      Nat.card (B.lower n) * Nat.card (F.lower 0)) {s : ℝ} (hs : 0 ≤ s) :
    F.herbrandFunction s ≤ B.herbrandFunction s := by
  have h (n : ℕ) : F.herbrandSlope n ≤ B.herbrandSlope n := by
    unfold AntitoneNormalSubgroupFiltration.herbrandSlope
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.card_pos (α:=F.lower 0))
      (by exact_mod_cast Nat.card_pos (α:=B.lower 0))]
    exact_mod_cast hc (n+1)
  rw [F.herbrandFunction_of_floor hs _ rfl,B.herbrandFunction_of_floor hs _ rfl]
  exact add_le_add (sum_le_sum fun i _ => h i)
    (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr (Nat.floor_le hs)))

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

theorem lower_ratio (t : ℝ) (ht : 0 ≤ t) :
    Nat.card (D₁ t) * Nat.card (D₂ 0) ≤ Nat.card (D₂ t) * Nat.card (D₁ 0) := by
  have hm (s : ℝ) := order_image (inc K L E) (res K L E)
    (restrict_range K L E) (inc_inj K L E) (L:=D₂ s) (M:=D₁ s)
    (fun x => lower_inc K L E x s)
  have hu : (D₁ t).map (res K L E) ≤ (D₁ 0).map (res K L E) :=
    Subgroup.map_mono (lowerRamificationGroup_antitone hK ht)
  rw [← hm t,← hm 0,mul_left_comm (Nat.card (D₂ t))]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Subgroup.card_le_of_le hu)) |>.trans_eq
    (Nat.mul_assoc _ _ _)

theorem psi_compare {t : ℝ} (ht : 0 ≤ t) :
    inverseHerbrandFunctionOfUniqueExtension hL t ≤
      inverseHerbrandFunctionOfUniqueExtension hK t := by
  have hr (n : ℕ) := lower_ratio K L E n (Nat.cast_nonneg _)
  have hh := herbrand_compare (lowerRamificationFiltrationOfUniqueExtension hK)
    (lowerRamificationFiltrationOfUniqueExtension hL)
    (fun n => by simp only [lowerRamificationFiltrationOfUniqueExtension_lower,Nat.cast_zero]; exact hr n)
    (psi_nonneg hL ht)
  apply (herbrandFunctionOfUniqueExtension_strictMono hK).le_iff_le.mp
  rw [herbrandFunctionOfUniqueExtension_psi]
  exact hh.trans_eq (herbrandFunctionOfUniqueExtension_psi hL t)

theorem inc_upper {t : ℝ} (ht : 0 ≤ t) {x : Gal(E/L)} (hx : inc K L E x ∈ U₁ t) :
    x ∈ U₂ t :=
  (lower_inc K L E x _).mp (lowerRamificationGroup_antitone hK (psi_compare K L E ht) hx)

end
end UnitDistance.BinaryTower.Ramification.Compare
