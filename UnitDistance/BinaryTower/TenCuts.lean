module

public import UnitDistance.BinaryTower.Price

@[expose] public section

/-! Exact geometric series for the common cutoff of the ten-mark tower. -/

namespace UnitDistance.BinaryTower
set_option maxHeartbeats 22000000
set_option maxRecDepth 20000

def t10 : ℚ := 399/2500
theorem t10_pos : 0 < t10 := by decide +kernel
theorem t10_lt : t10 < 1 := by decide +kernel

def tenPlan : Plan := ⟨t10,29,96,t10_pos,t10_lt⟩

def cutF : Cut where
  a := 206992
  b := 131071
  period := 34
  jump := 27131062416
  gain := 12
  den := by decide
  lo := by decide
  hi := by decide
  len := by decide
  cycle := by decide +kernel
  bits := by decide +kernel
  gain_pos := by decide

theorem series_F_bounds :
    9131744000 / 10^12 < cutF.total t10 ∧ cutF.total t10 < 9131744001 / 10^12 :=
  by decide +kernel

theorem price_series_F :
    HasSum (fun n : ℕ => (cutF.weight t10 n : ℝ)) (cutF.total t10 : ℝ) :=
  cutF.all_terms t10_pos t10_lt

end UnitDistance.BinaryTower
