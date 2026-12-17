module

public import UnitDistance.Ihara.Eight.Final

@[expose] public section

open UnitDistance.Ihara

/-- The binary Ihara constant is at least 16382/45843. -/
theorem BinaryIhara.lower_bound :
    (((16382 / 45843 : ℚ) : ℝ) : EReal) ≤ Curve.ihara :=
  UnitDistance.Ihara.Eight.ihara_lower
