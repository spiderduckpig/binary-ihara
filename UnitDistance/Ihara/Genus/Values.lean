module

public import UnitDistance.Ihara.Six.Interface
public import UnitDistance.Ihara.Pairing.Basic

@[expose] public section

/-!
# Places induced by normalized orders

The valuation on a branch uses the restriction of the order on the
ambient local model. This does not require the model to act faithfully
on the cover. A pole still clears all denominators in the branch field.
-/
namespace UnitDistance.Ihara.Genus
open _root_.Ihara.Ram Curve Filter LaurentSeries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K L E : Type} [Field K] [Field L] [Field E]

def valuationRing (w : OrderFn E) : ValuationSubring E where
  toSubring := w.ringOfIntegers
  mem_or_inv_mem' x := by
    change w.AtLeast 0 x ∨ w.AtLeast 0 x⁻¹
    rw [w.atLeast_zero,w.atLeast_zero,w.inv,neg_nonneg]
    exact le_total _ _

theorem valuation_iff (w : OrderFn E) (x : E) :
    (valuationRing w).valuation x ≤ 1 ↔ w.AtLeast 0 x :=
  (valuationRing w).valuation_le_one_iff x

theorem order_clear (w : OrderFn E) {a : E} (ha : w.v a < 0) (b : E) :
    ∀ᶠ n : ℕ in atTop, w.AtLeast 0 (a⁻¹ ^ n * b) := by
  have h : 0 < w.v a⁻¹ := by rwa [w.inv,neg_pos]
  obtain ⟨N,hN⟩ := exists_nat_gt (-w.v b / w.v a⁻¹)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : (N:ℚ) ≤ n := by exact_mod_cast hn
  have hlt := (div_lt_iff₀ h).mp (hN.trans_le hle)
  exact (((w.exact_bound a⁻¹).pow n).mul (w.exact_bound b)).mono (by linarith)

theorem pole_of_order (v : Place K) (w : OrderFn E) (j : v.L →+* E)
    (hv : ∀ y, v.ν y ≤ 1 ↔ w.AtLeast 0 (j y))
    {x : K} (hx : ¬ w.AtLeast 0 (j (v.loc x))) : v.Pole x := by
  refine ⟨lt_of_not_ge (fun h => hx ((hv _).mp h)),?_⟩
  intro y
  have h : w.v (j (v.loc x)) < 0 := lt_of_not_ge (fun he => hx (w.atLeast_zero.mpr he))
  filter_upwards [order_clear w h (j y)] with n hn
  rw [hv,map_mul,map_pow,map_inv₀,map_inv₀]
  exact hn

theorem small_transfer (v : Place K) (u : Place L) (f : v.L →+* u.L)
    (h : ∀ y, v.ν y ≤ 1 ↔ u.ν (f y) ≤ 1) (y : v.L) (hy : v.ν y < 1) :
    u.ν (f y) < 1 := by
  by_cases hy' : y = 0
  · simp [hy']
  have hn : 0 < v.ν y := v.ν.pos_iff.mpr hy'
  have hn' : 0 < u.ν (f y) :=
    u.ν.pos_iff.mpr ((map_ne_zero_iff f f.injective).mpr hy')
  have hi : ¬ u.ν (f y⁻¹) ≤ 1 := by
    rw [← h,map_inv₀,not_le,one_lt_inv₀ hn]
    exact hy
  rwa [map_inv₀,map_inv₀,not_le,one_lt_inv₀ hn'] at hi

def liftRational (v : Place K) (u : Place L) (f : v.L →+* u.L)
    (h : ∀ y, v.ν y ≤ 1 ↔ u.ν (f y) ≤ 1) (r : u.Rational) : v.Rational where
  res := r.res.comp ((f.comp v.whole.val.toRingHom).codRestrict u.whole
    (fun x => (h _).mp x.property))
  small x hx := r.small _ (small_transfer v u f h x.val hx)

end
end UnitDistance.Ihara.Genus
