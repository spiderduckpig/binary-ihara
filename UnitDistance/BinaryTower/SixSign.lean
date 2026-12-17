module

public import UnitDistance.BinaryTower.RowsC
public import UnitDistance.BinaryTower.RowsD
public import UnitDistance.BinaryTower.RowsE

@[expose] public section

/-!
# The sign of the six-mark inequality

The coefficient of each local term includes the entire nominal tail.
The mask bound permits four independent components of the common row.
Three would not suffice for this test.
-/

namespace UnitDistance.BinaryTower
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def priceC : ℚ := (sixPlan 23).price cutC rowsC

theorem price_C :
    28202119009 / 10^11 < priceC ∧ priceC < 28202119028 / 10^11 := by
  unfold priceC Plan.price
  have he := series_C_bounds
  have hs := savings_C
  simp only [sixPlan,t6] at *
  constructor
  · apply lt_max_of_lt_right
    linarith
  · exact max_lt (by norm_num) (by linarith)

def priceD : ℚ := (sixPlan 29).price cutD rowsD

theorem price_D :
    18738127433 / 10^11 < priceD ∧ priceD < 18738127452 / 10^11 := by
  unfold priceD Plan.price
  have he := series_D_bounds
  have hs := savings_D
  simp only [sixPlan,t6] at *
  constructor
  · apply lt_max_of_lt_right
    linarith
  · exact max_lt (by norm_num) (by linarith)

def priceE : ℚ := (sixPlan 29).price cutE rowsE

theorem price_E :
    18801771962 / 10^11 < priceE ∧ priceE < 18801771981 / 10^11 := by
  unfold priceE Plan.price
  have he := series_E_bounds
  have hs := savings_E
  simp only [sixPlan,t6] at *
  constructor
  · apply lt_max_of_lt_right
    linarith
  · exact max_lt (by norm_num) (by linarith)

namespace Six
def dependence (rank : ℕ) : ℚ := t6^2*(1-(t6/(1+t6))^rank)
def cost (rank : ℕ) : ℚ :=
  1 - 12*t6 + 6*t6^2/(1+t6) + priceC + priceD + 2*priceE - dependence rank

theorem six : -(5953/10^8) < cost 6 ∧ cost 6 < -(5952/10^8) := by
  unfold cost dependence t6
  constructor <;> linarith [price_C.1,price_C.2,price_D.1,price_D.2,price_E.1,price_E.2]

theorem four : cost 4 < -(49/10^6) := by
  unfold cost dependence t6
  linarith [price_C.2,price_D.2,price_E.2]

theorem three : 13/10^6 < cost 3 := by
  unfold cost dependence t6
  linarith [price_C.1,price_D.1,price_E.1]

theorem upper_negative : (1:ℝ) - 12*(t6:ℝ) + 6*(t6:ℝ)^2/(1+t6) +
    (priceC:ℝ) + priceD + 2*priceE - (dependence 4 : ℝ) < -(49/10^6) := by
  have h := (Rat.cast_lt (K := ℝ)).mpr four
  unfold cost at h
  push_cast at h
  exact h

theorem obstruction (H c d e cyclic common err : ℝ) (hH : 0 ≤ H)
    (hc : c ≤ (priceC:ℝ)*H) (hd : d ≤ (priceD:ℝ)*H) (he : e ≤ 2*(priceE:ℝ)*H)
    (hk : cyclic ≤ 6*(t6:ℝ)^2/(1+t6)*H)
    (hr : (dependence 4:ℝ)*H ≤ common) (hε : err < 1) :
    (1 - 12*(t6:ℝ))*H + c + d + e + cyclic - common + err < 1 := by
  have h := mul_le_mul_of_nonneg_right (le_of_lt upper_negative) hH
  linarith

theorem no_bounded_truncations
    (H c d e cyclic common err : ℕ → ℝ)
    (herr : Filter.Tendsto err Filter.atTop (nhds 0))
    (bounds : ∀ n, 0 ≤ H n ∧ c n ≤ (priceC:ℝ)*H n ∧ d n ≤ (priceD:ℝ)*H n ∧
      e n ≤ 2*(priceE:ℝ)*H n ∧ cyclic n ≤ 6*(t6:ℝ)^2/(1+t6)*H n ∧
      (dependence 4:ℝ)*H n ≤ common n)
    (cycles : ∀ n, 1 ≤ (1 - 12*(t6:ℝ))*H n + c n + d n + e n + cyclic n -
      common n + err n) : False := by
  obtain ⟨n, hn⟩ := (herr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).exists
  obtain ⟨hp,hc,hd,he,hk,hr⟩ := bounds n
  exact (obstruction _ _ _ _ _ _ _ hp hc hd he hk hr hn).not_ge (cycles n)

end Six
end UnitDistance.BinaryTower
