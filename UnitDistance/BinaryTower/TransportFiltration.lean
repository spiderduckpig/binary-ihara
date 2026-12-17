module

public import UnitDistance.BinaryTower.CutRing

@[expose] public section

/-! Through any level at which the upper group still detects
the entire base extension the two upper filtrations agree on
the relative Galois group. Hence correcting a lift of inertia
at that level preserves every shallower marked action. -/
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


theorem herbrand_equal {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (F : AntitoneNormalSubgroupFiltration G) (B : AntitoneNormalSubgroupFiltration H)
    {s : ℝ} (hs : 0 ≤ s) (hc : ∀ n : ℕ, (n:ℝ) < s →
      Nat.card (F.lower (n+1)) * Nat.card (B.lower 0) =
      Nat.card (B.lower (n+1)) * Nat.card (F.lower 0)) :
    F.herbrandFunction s = B.herbrandFunction s := by
  have he (n : ℕ) (hn : (n:ℝ) < s) : F.herbrandSlope n = B.herbrandSlope n := by
    unfold AntitoneNormalSubgroupFiltration.herbrandSlope
    rw [div_eq_div_iff (by exact_mod_cast (Nat.card_pos (α:=F.lower 0)).ne')
      (by exact_mod_cast (Nat.card_pos (α:=B.lower 0)).ne')]
    exact_mod_cast hc n hn
  rw [F.herbrandFunction_of_floor hs _ rfl,B.herbrandFunction_of_floor hs _ rfl]
  congr 1
  · exact sum_congr rfl (fun n hn => he n
      ((Nat.cast_lt.mpr (mem_range.mp hn)).trans_le (Nat.floor_le hs)))
  rcases (Nat.floor_le hs).eq_or_lt with h|h
  · simp only [h,sub_self,zero_mul]
  · rw [he _ h]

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


theorem lower_next {s : ℝ} {n : ℕ} (hn : (n:ℝ) < s) :
    D₁ s ≤ D₁ ((n+1 : ℕ):ℝ) := by
  intro g hg
  change g ∈ lowerRamificationGroup hK ((n+1:ℕ):ℝ)
  rw [mem_lowerRamificationGroup_nat_iff]
  intro a
  apply Ideal.pow_le_pow_right _ (hg a)
  have hh : (n:ℤ)+1 < ⌈s+1⌉ := by rw [Int.lt_ceil]; push_cast; linarith
  unfold realRamificationExponent
  omega

theorem psi_full {s : ℝ} (hs : 0 ≤ s) (hfull : localUpperRamificationGroup K L s = ⊤) :
    inverseHerbrandFunctionOfUniqueExtension hL s =
      inverseHerbrandFunctionOfUniqueExtension hK s := by
  have hm (t : ℝ) (ht : U₁ s ≤ D₁ t) :
      Nat.card (D₁ t) = Nat.card (⊤ : Subgroup Gal(L/K)) * Nat.card (D₂ t) := by
    have hu : (D₁ t).map (res K L E) = ⊤ := by
      apply top_unique
      rw [← hfull,← upper_restrict K L E]
      exact Subgroup.map_mono ht
    rw [← order_image (inc K L E) (res K L E) (restrict_range K L E)
      (inc_inj K L E) (L:=D₂ t) (M:=D₁ t) (fun x => lower_inc K L E x t),hu]
  have hz := hm 0 (lowerRamificationGroup_antitone hK (psi_nonneg hK hs))
  have hh := herbrand_equal (lowerRamificationFiltrationOfUniqueExtension hL)
    (lowerRamificationFiltrationOfUniqueExtension hK) (psi_nonneg hK hs) (by
      intro n hn
      have ht := hm _ (lower_next K E hn)
      simp only [lowerRamificationFiltrationOfUniqueExtension_lower,Nat.cast_zero]
      change Nat.card (D₂ ((n+1:ℕ):ℝ)) * Nat.card (D₁ 0) =
        Nat.card (D₁ ((n+1:ℕ):ℝ)) * Nat.card (D₂ 0)
      rw [ht,hz]
      ring)
  apply (herbrandFunctionOfUniqueExtension_strictMono hL).injective
  exact (herbrandFunctionOfUniqueExtension_psi hL s).trans
    (hh.trans (herbrandFunctionOfUniqueExtension_psi hK s)).symm

theorem upper_full {s : ℝ} (hs : 0 ≤ s) (hfull : localUpperRamificationGroup K L s = ⊤)
    (x : Gal(E/L)) : inc K L E x ∈ U₁ s ↔ x ∈ U₂ s := by
  change inc K L E x ∈ D₁ (inverseHerbrandFunctionOfUniqueExtension hK s) ↔
    x ∈ D₂ (inverseHerbrandFunctionOfUniqueExtension hL s)
  rw [psi_full K L E hs hfull,lower_inc]

theorem correct {s : ℝ} (hs : 0 ≤ s) (hfull : localUpperRamificationGroup K L s = ⊤)
    (x : Gal(E/K)) (hx : x ∈ U₁ 0) :
    ∃ y ∈ U₂ 0, ∃ z ∈ U₁ s, x = inc K L E y * z := by
  obtain ⟨z,hz,he⟩ : res K L E x ∈ (U₁ s).map (res K L E) := by
    rw [upper_restrict,hfull]
    exact Subgroup.mem_top _
  obtain ⟨y,hy⟩ := inc_lift K L E (show res K L E (x*z⁻¹) = 1 by
    rw [map_mul,map_inv,he,mul_inv_cancel])
  refine ⟨y,?_,z,hz,?_⟩
  · apply inc_upper K L E le_rfl
    have hu : z ∈ U₁ 0 :=
      lowerRamificationGroup_antitone hK
        ((inverseHerbrandFunctionOfUniqueExtension_strictMono hK).monotone hs) hz
    rw [hy]
    exact (U₁ 0).mul_mem hx ((U₁ 0).inv_mem hu)
  · rw [hy,inv_mul_cancel_right]

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
