module

public import UnitDistance.BinaryTower.RowsA
public import UnitDistance.BinaryTower.RowsB

@[expose] public section

/-!
# The eight-mark Hilbert inequality

All terms in the binary series are charged in full before subtracting
the selected savings. The rational sign survives when only four of the
six independent directions of the shared quadratic row are used.
-/

namespace UnitDistance.BinaryTower
set_option autoImplicit false
set_option maxHeartbeats 1400000

def priceA : ℚ := price cutA rowsA
def priceB : ℚ := price cutB rowsB

theorem price_A :
    189873599 / 10^9 < priceA ∧ priceA < 189873600 / 10^9 := by
  unfold priceA price Plan.price
  have he := series_A_bounds
  have hs := savings_A
  unfold saving at hs
  simp only [standard,test] at *
  constructor
  · apply lt_max_of_lt_right
    linarith
  · exact max_lt (by norm_num) (by linarith)

theorem price_B :
    177821581 / 10^9 < priceB ∧ priceB < 177821583 / 10^9 := by
  unfold priceB price Plan.price
  have he := series_B_bounds
  have hs := savings_B
  unfold saving at hs
  simp only [standard,test] at *
  constructor
  · apply lt_max_of_lt_right
    linarith
  · exact max_lt (by norm_num) (by linarith)

def dependence (rank : ℕ) : ℚ := test^2*(1-(test/(1+test))^rank)
def cost (rank : ℕ) : ℚ :=
  1 - 12*test + 8*test^2/(1+test) + 3*priceA + priceB - dependence rank

theorem six : -(3037/10^8) < cost 6 ∧ cost 6 < -(3036/10^8) := by
  unfold cost dependence test
  constructor <;> linarith [price_A.1, price_A.2, price_B.1, price_B.2]

theorem four : cost 4 < -(21/10^6) := by
  unfold cost dependence test
  linarith [price_A.2, price_B.2]

theorem three : 32/10^6 < cost 3 := by
  unfold cost dependence test
  linarith [price_A.1, price_B.1]

theorem upper_negative : (1:ℝ) - 12*(test:ℝ) + 8*(test:ℝ)^2/(1+test) +
    3*(priceA:ℝ) + priceB - (dependence 4 : ℝ) < -(21/10^6) := by
  have h := (Rat.cast_lt (K := ℝ)).mpr four
  unfold cost at h
  push_cast at h
  exact h

/-- Scalar conclusion of the filtered relation argument. Each charge is
already multiplied by the Hilbert mass H. An additive error less than one
is allowed, for use with the last row of a truncation. -/
theorem obstruction (H left right cyclic common err : ℝ) (hH : 0 ≤ H)
    (ha : left ≤ 3*(priceA:ℝ)*H) (hb : right ≤ (priceB:ℝ)*H)
    (hc : cyclic ≤ 8*(test:ℝ)^2/(1+test)*H)
    (hd : (dependence 4:ℝ)*H ≤ common) (he : err < 1) :
    (1 - 12*(test:ℝ))*H + left + right + cyclic - common + err < 1 := by
  have h := mul_le_mul_of_nonneg_right (le_of_lt upper_negative) hH
  linarith

/-- Thus an identity cycle count with a vanishing error contradicts a
finite upper bound for the Hilbert series. -/
theorem no_bounded_truncations
    (H left right cyclic common err : ℕ → ℝ)
    (herr : Filter.Tendsto err Filter.atTop (nhds 0))
    (bounds : ∀ n, 0 ≤ H n ∧ left n ≤ 3*(priceA:ℝ)*H n ∧ right n ≤ (priceB:ℝ)*H n ∧
      cyclic n ≤ 8*(test:ℝ)^2/(1+test)*H n ∧ (dependence 4:ℝ)*H n ≤ common n)
    (cycles : ∀ n, 1 ≤ (1 - 12*(test:ℝ))*H n + left n + right n + cyclic n -
      common n + err n) : False := by
  obtain ⟨n, hn⟩ := (herr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).exists
  obtain ⟨hp,ha,hb,hc,hd⟩ := bounds n
  exact (obstruction _ _ _ _ _ _ hp ha hb hc hd hn).not_ge (cycles n)

end UnitDistance.BinaryTower
