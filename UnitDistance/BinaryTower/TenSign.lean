module

public import UnitDistance.BinaryTower.RowsF

@[expose] public section

/-!
# The sign of the ten-mark inequality

The coefficient of each local term includes the entire nominal tail.
The mask bound permits three independent components of the common row.
Two would not suffice for this test.
-/

namespace UnitDistance.BinaryTower
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def priceF : ℚ := tenPlan.price cutF rowsF

theorem price_F :
    180218612320 / 10^12 < priceF ∧ priceF < 180218612350 / 10^12 := by
  unfold priceF Plan.price
  have he := series_F_bounds
  have hs := savings_F
  simp only [tenPlan,t10] at *
  constructor
  · apply lt_max_of_lt_right
    linarith
  · exact max_lt (by norm_num) (by linarith)

namespace Ten
def dependence (rank : ℕ) : ℚ := t10^2*(1-(t10/(1+t10))^rank)
def cost (rank : ℕ) : ℚ :=
  1 - 12*t10 + 10*t10^2/(1+t10) + 4*priceF - dependence rank

theorem six : -(134206/10^9) < cost 6 ∧ cost 6 < -(134205/10^9) := by
  unfold cost dependence t10
  constructor <;> linarith [price_F.1,price_F.2]

theorem three : cost 3 < -(67/10^6) := by
  unfold cost dependence t10
  linarith [price_F.2]

theorem two : 348/10^6 < cost 2 := by
  unfold cost dependence t10
  linarith [price_F.1]

theorem upper_negative : (1:ℝ) - 12*(t10:ℝ) + 10*(t10:ℝ)^2/(1+t10) +
    4*(priceF:ℝ) - (dependence 3 : ℝ) < -(67/10^6) := by
  have h := (Rat.cast_lt (K := ℝ)).mpr three
  unfold cost at h
  push_cast at h
  exact h

/-- Each finite approximation may overshoot the limiting price by 10⁻⁵. -/
noncomputable def allowed : ℝ := (priceF:ℝ) + 1/10^5

theorem obstruction (H c d e f cyclic common err : ℝ) (hH : 0 ≤ H)
    (hc : c ≤ allowed*H) (hd : d ≤ allowed*H)
    (he : e ≤ allowed*H) (hf : f ≤ allowed*H)
    (hk : cyclic ≤ 10*(t10:ℝ)^2/(1+t10)*H)
    (hr : (dependence 3:ℝ)*H ≤ common) (hε : err < 1) :
    (1 - 12*(t10:ℝ))*H + c + d + e + f + cyclic - common + err < 1 := by
  have h := mul_le_mul_of_nonneg_right (le_of_lt upper_negative) hH
  unfold allowed at hc hd he hf
  linarith

end Ten
end UnitDistance.BinaryTower
