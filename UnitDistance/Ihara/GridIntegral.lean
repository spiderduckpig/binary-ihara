module

public import UnitDistance.Ihara.LocalIntegral

@[expose] public section

/-!
# Integral coefficient test in the positive-order convention

If p has the first positive order in the coefficient field, a new
generator with square of the same value as p has odd order on the
refined grid. The two terms cannot cancel at leading order.
-/
namespace UnitDistance.Ihara.Local
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
  {ν : Valuation E Γ} {u : Γ} {a b p y : E}

theorem OnGrid.small_iff (h : OnGrid ν u a) (hu : 0 < u) (hl : u < 1) :
    ν a < 1 ↔ ν a ≤ u := by
  refine ⟨?_,fun he => he.trans_lt hl⟩
  intro ha
  by_cases h0 : a = 0
  · rw [h0,map_zero]; exact hu.le
  obtain ⟨m,hm⟩ := h h0
  have hd := zpow_right_strictAnti₀ hu hl
  have h1 : (0:ℤ) < m := hd.lt_iff_gt.mp (by simpa [← hm] using ha : u^m < u^(0:ℤ))
  rw [hm]
  simpa only [zpow_one] using hd.antitone (show (1:ℤ) ≤ m by omega)

theorem OnGrid.divide (h : OnGrid ν (ν p) a) (hp : 0 < ν p) (hl : ν p < 1) :
    ν a < 1 ↔ ν (a/p) ≤ 1 := by
  rw [h.small_iff hp hl,map_div₀,div_le_one₀ hp]

theorem odd_value (hp : 0 < ν y) (hl : ν y < 1)
    (ha : OnGrid ν (ν y ^ 2) a) (hb : OnGrid ν (ν y ^ 2) b) :
    ν (a+b*y) = max (ν a) (ν (b*y)) := by
  by_cases h1 : a = 0
  · simp [h1]
  by_cases h2 : b = 0
  · simp [h2]
  obtain ⟨i,hi⟩ := onGrid_even ν ha h1
  obtain ⟨j,hj⟩ := onGrid_even ν hb h2
  apply ν.map_add_of_distinct_val
  rw [map_mul,hi,hj,← zpow_add_one₀ hp.ne']
  exact (zpow_right_strictAnti₀ hp hl).injective.ne (by omega)

theorem odd_grid (hp : 0 < ν y) (hl : ν y < 1)
    (ha : OnGrid ν (ν y ^ 2) a) (hb : OnGrid ν (ν y ^ 2) b) :
    OnGrid ν (ν y) (a+b*y) := by
  intro h
  have hn := ν.ne_zero_iff.mpr h
  rw [odd_value hp hl ha hb] at hn ⊢
  rcases le_total (ν a) (ν (b*y)) with h'|h'
  · rw [max_eq_right h'] at hn ⊢
    have hb' : b ≠ 0 := by intro he; simp [he] at hn
    obtain ⟨j,hj⟩ := onGrid_even ν hb hb'
    exact ⟨2*j+1,by rw [map_mul,hj,zpow_add_one₀ hp.ne']⟩
  · rw [max_eq_left h'] at hn ⊢
    obtain ⟨i,hi⟩ := onGrid_even ν ha (ν.ne_zero_iff.mp hn)
    exact ⟨_,hi⟩

theorem odd_bound (hp : 0 < ν y) (hl : ν y < 1)
    (hb : OnGrid ν (ν y ^ 2) b) : ν (b*y) ≤ 1 ↔ ν b ≤ 1 := by
  rw [map_mul]
  refine ⟨?_,fun h => mul_le_one₀ h zero_le hl.le⟩
  intro h
  by_cases h0 : b = 0
  · simp [h0]
  obtain ⟨j,hj⟩ := onGrid_even ν hb h0
  rw [hj,← zpow_add_one₀ hp.ne'] at h
  rw [hj]
  have hd := zpow_right_strictAnti₀ hp hl
  have hm : (0:ℤ) ≤ 2*j+1 := hd.le_iff_ge.mp (by simpa using h : ν y^(2*j+1) ≤ ν y^(0:ℤ))
  simpa using hd.antitone (show (0:ℤ) ≤ 2*j by omega)

theorem regular_pair (hp : 0 < ν y) (hl : ν y < 1)
    (ha : OnGrid ν (ν y ^ 2) a) (hb : OnGrid ν (ν y ^ 2) b) :
    ν (a+b*y) ≤ 1 ↔ ν a ≤ 1 ∧ ν b ≤ 1 := by
  rw [odd_value hp hl ha hb,max_le_iff,odd_bound hp hl hb]

end
end UnitDistance.Ihara.Local
