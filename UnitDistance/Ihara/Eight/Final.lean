module

public import UnitDistance.Ihara.Eight.RowBound
public import UnitDistance.Ihara.Three.Criterion

@[expose] public section

/-!
# An Ihara bound over the binary field

The elliptic base has five split rational points. The only ramification
is at a degree-seven place, with upper break bounded by 24554/8191.
The degree-eight tests and two-letter terminal delay certify the
weighted rank estimate at 22/51.
-/

namespace UnitDistance.Ihara.Eight
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

theorem estimate : Three.Estimate cut Prices.t Prices.R := by
  intro P _ _ N L r hp hm hn hle hr x hx h0 v hv
  exact row_bound hp hm hn hle hr x hx h0 v hv

theorem slope_eq : 7*High.charge cut/2 = 229215/16382 := by decide +kernel

/-- Arbitrarily large covers with five rational points per sheet
and genus at most one plus 229215/16382 times the degree. -/
theorem curves : Higher.Layers 5 (229215/16382) := by
  rw [← slope_eq]
  exact Three.layers Prices.t_pos Prices.t_lt Prices.sign estimate

/-- The binary Ihara constant is at least 16382/45843. -/
theorem ihara_lower : (((16382 / 45843 : ℚ) : ℝ) : EReal) ≤ Curve.ihara := by
  have h := Higher.lower (by decide +kernel : (0:ℚ) < 229215/16382) curves
  rw [show ((5:ℕ) : ℚ) / (229215/16382) = 16382/45843 by decide +kernel] at h
  exact h

theorem improves : (234/655:ℚ) < 46810/130993 ∧
    (46810/130993:ℚ) < 35735/100000 ∧ (35735/100000:ℚ) < 16382/45843 := by
  decide +kernel

theorem above_035735 : (((35735 / 100000 : ℚ) : ℝ) : EReal) < Curve.ihara := by
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) ihara_lower
  exact_mod_cast improves.2.2

end
end UnitDistance.Ihara.Eight
