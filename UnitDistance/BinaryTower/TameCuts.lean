module

public import UnitDistance.BinaryTower.Price

@[expose] public section

/-! Exact geometric series for the two cutoffs at the three dyadic places. -/

namespace UnitDistance.BinaryTower
set_option maxHeartbeats 22000000
set_option maxRecDepth 20000

def t18 : ℚ := 172786/1000000
theorem t18_pos : 0 < t18 := by decide +kernel
theorem t18_lt : t18 < 1 := by decide +kernel

def tamePlan : Plan := ⟨t18,29,96,t18_pos,t18_lt⟩

def cutG : Cut where
  a := 207529
  b := 131071
  period := 17
  jump := 207529
  gain := 8
  den := by decide
  lo := by decide
  hi := by decide
  len := by decide
  cycle := by decide +kernel
  bits := by decide +kernel
  gain_pos := by decide

theorem series_G_bounds :
    11394554418 / 10^12 < cutG.total t18 ∧ cutG.total t18 < 11394554419 / 10^12 :=
  by decide +kernel

theorem price_series_G :
    HasSum (fun n : ℕ => (cutG.weight t18 n : ℝ)) (cutG.total t18 : ℝ) :=
  cutG.all_terms t18_pos t18_lt

def cutH : Cut where
  a := 209480
  b := 131071
  period := 34
  jump := 27457172040
  gain := 14
  den := by decide
  lo := by decide
  hi := by decide
  len := by decide
  cycle := by decide +kernel
  bits := by decide +kernel
  gain_pos := by decide

theorem series_H_bounds :
    11580585457 / 10^12 < cutH.total t18 ∧ cutH.total t18 < 11580585458 / 10^12 :=
  by decide +kernel

theorem price_series_H :
    HasSum (fun n : ℕ => (cutH.weight t18 n : ℝ)) (cutH.total t18 : ℝ) :=
  cutH.all_terms t18_pos t18_lt

end UnitDistance.BinaryTower
