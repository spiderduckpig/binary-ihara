module

public import UnitDistance.BinaryTower.RowsG
public import UnitDistance.BinaryTower.RowsH

@[expose] public section

/-!
# Two cutoffs for a degree-eighteen base

The third local term is evaluated at the prime fixed by complex
conjugation. At the odd prime use the elementary quotient of order
four. There are two marked Frobenius squares. The common row is charged
at rank four and each wild contribution is rounded upward.
-/

namespace UnitDistance.BinaryTower
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def priceG : ℚ := tamePlan.price cutG rowsG

theorem price_G :
    212306905100 / 10^12 < priceG ∧ priceG < 212306905140 / 10^12 := by
  unfold priceG Plan.price
  have he := series_G_bounds
  have hs := savings_G
  simp only [tamePlan,t18] at *
  constructor
  · apply lt_max_of_lt_right
    linarith
  · exact max_lt (by norm_num) (by linarith)

def priceH : ℚ := tamePlan.price cutH rowsH

theorem price_H :
    209506899450 / 10^12 < priceH ∧ priceH < 209506899480 / 10^12 := by
  unfold priceH Plan.price
  have he := series_H_bounds
  have hs := savings_H
  simp only [tamePlan,t18] at *
  constructor
  · apply lt_max_of_lt_right
    linarith
  · exact max_lt (by norm_num) (by linarith)

namespace Tame
def dependence (rank : ℕ) : ℚ := t18^2*(1-(t18/(1+t18))^rank)
def two : ℚ := 2*t18 - 1 + 1/(1+t18)^2
def a : ℚ := 212316/10^6
def b : ℚ := 209519/10^6
def cost (rank : ℕ) : ℚ :=
  1 - 10*t18 + 2*t18^2/(1+t18) + 2*a + b + two - dependence rank

theorem four : -(19/10^6) < cost 4 ∧ cost 4 < -(18/10^6) := by
  norm_num [cost,a,b,two,dependence,t18]

theorem three : 0 < cost 3 := by
  norm_num [cost,a,b,two,dependence,t18]

theorem threshold :
    1 ≤ (a+1-7*t18)*356 ∧ 1 ≤ (b+1-7*t18)*60000 := by
  norm_num [a,b,t18]

theorem room :
    (priceG + 1 - 7*t18)*356 < 999/1000 ∧
    (priceH + 1 - 7*t18)*60000 < 3/10 := by
  rw [t18]
  constructor <;> linarith [price_G.2,price_H.2]

theorem negative :
    (1:ℝ) - 10*(t18:ℝ) + 2*(t18:ℝ)^2/(1+t18) +
      2*(a:ℝ) + b + two - (dependence 4:ℝ) < -(18/10^6) := by
  have h := (Rat.cast_lt (K := ℝ)).mpr four.2
  unfold cost at h
  push_cast at h
  exact h

end Tame
end UnitDistance.BinaryTower
