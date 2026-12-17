module

public import UnitDistance.Ihara.High.Cut
public import UnitDistance.BinaryTower.LaurentDVR

@[expose] public section

/-! # Upper ramification condition for cuts between two and three -/

namespace UnitDistance.Ihara.High
open ValuationTheory.DiscreteValuationField
open RamificationTheory.HilbertRamification.Higher
set_option autoImplicit false

/-- The upper groups are trivial strictly beyond the specified cut. -/
def Limited {K E : Type} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (base : CompleteDVF.{0,0} K) (Z : Cut) : Prop :=
  ∃ target : CompleteDVF.{0,0} E,
    ∃ _he : base.valuation.HasExtension target.valuation,
    ∃ h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      base.toDVF target.toDVF,
    ∀ t : ℝ, (Z.a : ℝ) / Z.b < t → upperRamificationGroupOfUniqueExtension h t = ⊥

end UnitDistance.Ihara.High
