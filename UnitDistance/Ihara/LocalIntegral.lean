module

public import UnitDistance.Ihara.WeakStep

@[expose] public section

/-!
# The three local lattices in a quadratic step

A primitive for a ramified step has value strictly between two consecutive
values of the old field. A constant primitive and its conjugate have integral
coordinates. A split step uses the same argument on two components.
-/
namespace UnitDistance.Ihara.Local
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
variable (ν : Valuation E Γ)

/-- Includes zero and every element whose value is an integral power of u. -/
def OnGrid (u : Γ) (x : E) : Prop := x ≠ 0 → ∃ m : ℤ, ν x = u^m

variable {y a b : E}

theorem onGrid_even (h : OnGrid ν (ν y ^ 2) a) (ha : a ≠ 0) :
    ∃ m : ℤ, ν a = ν y ^ (2*m) := by
  obtain ⟨m,hm⟩ := h ha
  refine ⟨m,?_⟩
  rw [hm,zpow_mul]
  norm_num

theorem onGrid_odd (hy : 1 < ν y) (h : OnGrid ν (ν y ^ 2) b) (hb : b ≠ 0) :
    ∃ m : ℤ, ν b = ν y ^ (2*m) ∧ ν (b*y) = ν y ^ (2*m+1) := by
  obtain ⟨m,hm⟩ := onGrid_even ν h hb
  have h0 : ν y ≠ 0 := ne_of_gt (zero_lt_one.trans hy)
  exact ⟨m,hm,by rw [map_mul,hm,zpow_add₀ h0,zpow_one]⟩

theorem ramified_value (hy : 1 < ν y)
    (ha : OnGrid ν (ν y ^ 2) a) (hb : OnGrid ν (ν y ^ 2) b) :
    ν (a+b*y) = max (ν a) (ν (b*y)) := by
  by_cases h1 : a = 0
  · simp [h1]
  by_cases h2 : b = 0
  · simp [h2]
  obtain ⟨i,hi⟩ := onGrid_even ν ha h1
  obtain ⟨j,_,hj⟩ := onGrid_odd ν hy hb h2
  have hne : ν a ≠ ν (b*y) := by
    rw [hi,hj]
    exact (zpow_right_strictMono₀ hy).injective.ne (by omega)
  rcases lt_or_gt_of_ne hne with h|h
  · rw [max_eq_right h.le,ν.map_add_eq_of_lt_right h]
  · rw [max_eq_left h.le,ν.map_add_eq_of_lt_left h]

theorem ramified_grid (hy : 1 < ν y)
    (ha : OnGrid ν (ν y ^ 2) a) (hb : OnGrid ν (ν y ^ 2) b) :
    OnGrid ν (ν y) (a+b*y) := by
  intro hn
  rw [ramified_value ν hy ha hb]
  rcases le_total (ν a) (ν (b*y)) with h|h
  · rw [max_eq_right h]
    have h2 : b ≠ 0 := by
      intro he
      have h0 : ν a = 0 := le_antisymm (by simpa [he] using h) zero_le
      exact hn (by simp [he,ν.zero_iff.mp h0])
    obtain ⟨j,_,hj⟩ := onGrid_odd ν hy hb h2
    exact ⟨2*j+1,hj⟩
  · rw [max_eq_left h]
    have h1 : a ≠ 0 := by
      intro he
      have h0 : ν (b*y) = 0 := le_antisymm (by simpa [he] using h) zero_le
      exact hn (by rw [he,ν.zero_iff.mp h0,zero_add])
    obtain ⟨i,hi⟩ := onGrid_even ν ha h1
    exact ⟨2*i,hi⟩

theorem odd_integral (hy : 1 < ν y) (hb : OnGrid ν (ν y ^ 2) b) :
    (ν (b*y) ≤ 1 ↔ ν b < 1) ∧ (ν (b*y) < 1 ↔ ν b < 1) := by
  by_cases h : b = 0
  · simp [h]
  obtain ⟨i,hi,hi'⟩ := onGrid_odd ν hy hb h
  rw [hi',hi,zpow_le_one_iff_right₀ hy,zpow_lt_one_iff_right₀ hy,
    zpow_lt_one_iff_right₀ hy]
  omega

theorem ramified_integral (hy : 1 < ν y)
    (ha : OnGrid ν (ν y ^ 2) a) (hb : OnGrid ν (ν y ^ 2) b) :
    ν (a+b*y) ≤ 1 ↔ ν a ≤ 1 ∧ ν b < 1 := by
  rw [ramified_value ν hy ha hb,max_le_iff,(odd_integral ν hy hb).left]

theorem ramified_residue (hy : 1 < ν y)
    (ha : OnGrid ν (ν y ^ 2) a) (hb : OnGrid ν (ν y ^ 2) b)
    (h : ν (a+b*y) ≤ 1) : ν (a+b*y-a) < 1 := by
  rw [add_sub_cancel_left]
  exact (odd_integral ν hy hb).right.mpr ((ramified_integral ν hy ha hb).mp h).2

theorem split_integral (hy : ν y ≤ 1) :
    (ν (a+b*y) ≤ 1 ∧ ν (a+b*(y+1)) ≤ 1) ↔ ν a ≤ 1 ∧ ν b ≤ 1 := by
  constructor
  · rintro ⟨h1,h2⟩
    have hb : ν b ≤ 1 := by
      rw [← show a+b*(y+1)-(a+b*y) = b by ring]
      exact ν.map_sub_le h2 h1
    have hby : ν (b*y) ≤ 1 := by
      rw [map_mul]
      exact mul_le_one₀ hb zero_le hy
    refine ⟨?_,hb⟩
    simpa using ν.map_sub_le h1 hby
  · rintro ⟨ha,hb⟩
    constructor
    · exact ν.map_add_le ha ((map_mul ν b y).trans_le (mul_le_one₀ hb zero_le hy))
    · exact ν.map_add_le ha ((map_mul ν b (y+1)).trans_le
        (mul_le_one₀ hb zero_le (ν.map_add_le hy (map_one ν).le)))

theorem inert_integral (hy : ν y ≤ 1)
    (σ : E ≃+* E) (hσ : ∀ z, ν (σ z) = ν z)
    (ha : σ a = a) (hb : σ b = b) (hs : σ y = y+1) :
    ν (a+b*y) ≤ 1 ↔ ν a ≤ 1 ∧ ν b ≤ 1 := by
  have he : ν (a+b*(y+1)) = ν (a+b*y) := by
    simpa only [map_add,map_mul,ha,hb,hs] using hσ (a+b*y)
  rw [← split_integral ν hy,he,and_self]

end
end UnitDistance.Ihara.Local
