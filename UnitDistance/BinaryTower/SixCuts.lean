module

public import UnitDistance.BinaryTower.Price

@[expose] public section

/-! Exact geometric series for the three cutoffs of the six-mark tower. -/

namespace UnitDistance.BinaryTower
set_option maxHeartbeats 22000000
set_option maxRecDepth 20000

def t6 : ℚ := 163/1000
theorem t6_pos : 0 < t6 := by decide +kernel
theorem t6_lt : t6 < 1 := by decide +kernel

def cutC : Cut where
  a := 25
  b := 19
  period := 18
  jump := 344925
  gain := 9
  den := by decide
  lo := by decide
  hi := by decide
  len := by decide
  cycle := by decide +kernel
  bits := by decide +kernel
  gain_pos := by decide

theorem series_C_bounds :
    3386127168 / 10^11 < cutC.total t6 ∧ cutC.total t6 < 3386127169 / 10^11 :=
  by decide +kernel

theorem price_series_C :
    HasSum (fun n : ℕ => (cutC.weight t6 n : ℝ)) (cutC.total t6 : ℝ) :=
  cutC.all_terms t6_pos t6_lt

def cutD : Cut where
  a := 182
  b := 115
  period := 44
  jump := 27841546609422
  gain := 25
  den := by decide
  lo := by decide
  hi := by decide
  len := by decide
  cycle := by decide +kernel
  bits := by decide +kernel
  gain_pos := by decide

theorem series_D_bounds :
    952725664 / 10^11 < cutD.total t6 ∧ cutD.total t6 < 952725665 / 10^11 :=
  by decide +kernel

theorem price_series_D :
    HasSum (fun n : ℕ => (cutD.weight t6 n : ℝ)) (cutD.total t6 : ℝ) :=
  cutD.all_terms t6_pos t6_lt

def cutE : Cut where
  a := 128
  b := 81
  period := 54
  jump := 28467197644613504
  gain := 27
  den := by decide
  lo := by decide
  hi := by decide
  len := by decide
  cycle := by decide +kernel
  bits := by decide +kernel
  gain_pos := by decide

theorem series_E_bounds :
    965774564 / 10^11 < cutE.total t6 ∧ cutE.total t6 < 965774565 / 10^11 :=
  by decide +kernel

theorem price_series_E :
    HasSum (fun n : ℕ => (cutE.weight t6 n : ℝ)) (cutE.total t6 : ℝ) :=
  cutE.all_terms t6_pos t6_lt

end UnitDistance.BinaryTower
