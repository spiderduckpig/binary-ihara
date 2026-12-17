module

public import UnitDistance.BinaryTower.DirectPrice

@[expose] public section

/-! Exact geometric series for the two dyads. The two periods have lengths twenty-one and sixteen. -/

namespace UnitDistance.BinaryTower.DirectGrowth
set_option maxHeartbeats 22000000
set_option maxRecDepth 20000

def cut8 : Cut where
  a := 3482793
  b := 2097151
  period := 21
  jump := 3482793
  gain := 9
  den := by decide
  lo := by decide
  hi := by decide
  len := by decide
  cycle := by decide +kernel
  bits := by decide +kernel
  gain_pos := by decide

theorem series_8_bounds :
    12060334411 / 10^12 < cut8.total tD ∧ cut8.total tD < 12060334412 / 10^12 :=
  by decide +kernel

theorem price_series_8 :
    HasSum (fun n : ℕ => (cut8.weight tD n : ℝ)) (cut8.total tD : ℝ) :=
  cut8.all_terms directPlan.pos directPlan.lt

def cut10 : Cut where
  a := 108713
  b := 65535
  period := 16
  jump := 108713
  gain := 7
  den := by decide
  lo := by decide
  hi := by decide
  len := by decide
  cycle := by decide +kernel
  bits := by decide +kernel
  gain_pos := by decide

theorem series_10_bounds :
    12359019491 / 10^12 < cut10.total tD ∧ cut10.total tD < 12359019492 / 10^12 :=
  by decide +kernel

theorem price_series_10 :
    HasSum (fun n : ℕ => (cut10.weight tD n : ℝ)) (cut10.total tD : ℝ) :=
  cut10.all_terms directPlan.pos directPlan.lt

theorem early_8 : cut8.early =
    [(2,7),(4,27),(6,107),(7,213),(9,851),(10,1701),(12,6803),(13,13605)] :=
  by decide +kernel

theorem early_10 : cut10.early =
    [(2,7),(4,27),(6,107),(7,213),(8,425),(10,1699),(12,6795)] :=
  by decide +kernel

theorem small_terms : cut8.firstBound = true ∧ cut10.firstBound = true :=
  by decide +kernel

end UnitDistance.BinaryTower.DirectGrowth
