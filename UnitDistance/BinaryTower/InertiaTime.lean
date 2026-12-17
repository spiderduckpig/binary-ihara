module

public import UnitDistance.MixedTower.Local.UpperTower
public import UnitDistance.MixedTower.Local.Different

@[expose] public section

/-! For the unique extension of a discrete valuation the order of a
base uniformizer is the order of the zeroth lower group. Use the
fixed-field formula at the full subgroup. -/
namespace UnitDistance.BinaryTower.Ramification.Local
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.HilbertRamification
open ValuationTheory.DiscreteValuationField IsDiscreteValuationRing
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section

variable {K E : Type} [Field K] [Field E] [Algebra K E]
    {base : DVF.{0,0} K} {target : DVF.{0,0} E}
    [base.valuation.HasExtension target.valuation]
    [FiniteDimensional K E] [IsGalois K E]
    [Algebra.IsSeparable base.residueField target.residueField]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      base target)

local notation "G" => Gal(E/K)
local notation "O" => target.valuationSubring
local notation "A" => base.valuationSubring
local notation "Z" => fixedFieldValuationSubringDVF (target:=target) (⊤ : Subgroup G)

theorem index_full : fixedFieldRamificationIndex (target:=target) (⊤ : Subgroup G) =
    Nat.card (lowerRamificationGroup h 0) := by
  rw [fixedFieldRamificationIndex_eq_card_depthLowerFiltration_zero h]
  let H := ((ramificationNumberDepthOfUniqueExtension h).depthLowerFiltration
    (⊤ : Subgroup G)).lower 0
  have he (a : (⊤ : Subgroup G)) : a ∈ H ↔ (a : G) ∈ lowerRamificationGroup h 0 := by
    change (((0+1 : ℕ) : ℕ∞) ≤ intrinsicRamificationNumberOfUniqueExtension h (a:G)) ↔ _
    simpa only [Nat.cast_zero] using
      (mem_lowerRamificationGroup_nat_iff_intrinsicRamificationNumberOfUniqueExtension_ge
        h 0 (a:G)).symm
  exact Nat.card_congr (show H ≃ lowerRamificationGroup h 0 from {
    toFun := fun a => ⟨a.val.val,(he _).mp a.property⟩
    invFun := fun a => ⟨⟨a.val,Subgroup.mem_top _⟩,(he _).mpr a.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl })

omit [Algebra.IsSeparable base.residueField target.residueField] in
theorem fixed_bijective : Function.Bijective (algebraMap A Z) := by
  constructor
  · intro a b he
    apply Subtype.ext
    apply (algebraMap K E).injective
    exact congrArg (fun z : Z => (z.val : E)) he
  intro z
  have hz : (z.val : E) ∈ IntermediateField.fixedField (⊤ : Subgroup G) := z.val.property
  rw [IsGalois.fixedField_top] at hz
  obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp hz
  have hu : base.valuation a ≤ 1 := by
    rw [← Valuation.HasExtension.val_map_le_one_iff
      (vR:=base.valuation) (vA:=target.valuation),ha]
    exact z.property
  exact ⟨⟨a,hu⟩,Subtype.ext (Subtype.ext ha)⟩

theorem time_order {t : A} (ht : Irreducible t) :
    addVal O (algebraMap A O t) = (Nat.card (lowerRamificationGroup h 0) : ℕ∞) := by
  letI : IsDiscreteValuationRing Z :=
    fixedFieldValuationSubringDVF_isDiscreteValuationRing h (⊤ : Subgroup G)
  let e : A ≃+* Z := RingEquiv.ofBijective (algebraMap A Z)
    (fixed_bijective (base:=base) (target:=target))
  have hh := addVal_fixedFieldValuationSubringToTarget_eq_ramificationIndex_nsmul
    h (⊤ : Subgroup G) (e t)
  rw [index_full h,addVal_uniformizer (ht.map e),nsmul_eq_mul,mul_one] at hh
  exact hh

end
end UnitDistance.BinaryTower.Ramification.Local
