module

public import UnitDistance.Ihara.Target

@[expose] public section

/-!
# Passing from covers to the binary Ihara constant

The order and genus may depend on the threshold. Only their lower
bounds and the affine upper bound on the genus are needed in the limit.
-/
namespace UnitDistance.Ihara.Higher
open Curve Filter
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def Layers (points : ℕ) (slope : ℚ) : Prop :=
  ∀ m : ℕ, ∃ d g : ℕ, m ≤ d ∧ d ≤ g ∧ (g:ℚ) ≤ 1 + (d:ℚ) * slope ∧
    HasCurve g (points*d)

theorem lower {points : ℕ} {slope : ℚ} (hs : 0 < slope) (h : Layers points slope) :
    ((((points:ℚ) / slope : ℚ) : ℝ) : EReal) ≤ ihara := by
  have hs' : 0 < (slope:ℝ) := by exact_mod_cast hs
  unfold ihara
  apply (le_limsup_iff (f:=atTop) (u:=score)).mpr
  intro y hy
  obtain ⟨r,hyr,hr⟩ := EReal.exists_between_coe_real hy
  have hr' := EReal.coe_lt_coe_iff.mp hr
  rw [Rat.cast_div,Rat.cast_natCast,lt_div_iff₀ hs'] at hr'
  have hgap : 0 < (points:ℝ) - r * (slope:ℝ) := sub_pos.mpr hr'
  obtain ⟨N,hN⟩ := exists_nat_gt (r / ((points:ℝ) - r * (slope:ℝ)))
  rw [div_lt_iff₀ hgap] at hN
  rw [frequently_atTop]
  intro m
  obtain ⟨d,g,hd,hg,hb,hc⟩ := h (max (max N m) 1)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hg' : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hb' : (g:ℝ) ≤ 1 + (d:ℝ) * (slope:ℝ) := by exact_mod_cast hb
  refine ⟨g,by omega,hyr.trans_le ((EReal.coe_le_coe_iff.mpr ?_).trans (score_ge hc))⟩
  rw [le_div_iff₀ hg']
  push_cast
  by_cases hr0 : 0 ≤ r
  · have hn : (N:ℝ) ≤ d := by exact_mod_cast (show N ≤ d by omega)
    have hv := hN.trans_le (mul_le_mul_of_nonneg_right hn hgap.le)
    nlinarith only [hv, mul_le_mul_of_nonneg_left hb' hr0]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr0) hg'.le).trans (by positivity)

end
end UnitDistance.Ihara.Higher
