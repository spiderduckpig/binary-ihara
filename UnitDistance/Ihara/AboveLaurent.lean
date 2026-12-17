module

public import UnitDistance.Ihara.Spaced
public import UnitDistance.Ihara.Reduction
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

/-!
# Extending the Laurent valuation

The new group of values can be arbitrary. Valuations are compared by
their unit balls, so this also handles an arbitrary finite ramification
index without choosing roots in a particular ordered group.
-/
namespace UnitDistance.Ihara.Series
open PowerSeries LaurentSeries Local
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {N E Γ : Type} [Field N] [Field E] [LinearOrderedCommGroupWithZero Γ]

def AboveLaurent (ν : Valuation E Γ) (f : N⸨X⸩ →+* E) : Prop :=
  ∀ x, ν (f x) ≤ 1 ↔ val N x ≤ 1

theorem extend_val (f : N⸨X⸩ →+* E) :
    ∃ W : ValuationSubring E, AboveLaurent W.valuation f := by
  let g := f.comp (inc N)
  have hi : Function.Injective g := f.injective.comp inc_inj
  let A := g.range
  let d : A := ⟨g X, X, rfl⟩
  have hn : ¬ IsUnit d := by
    intro h
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨q,hq⟩ := b.property
    have he : (X : N⟦X⟧)*q = 1 := by
      apply hi
      rw [map_mul,hq,map_one]
      exact congrArg (fun z : A => (z:E)) hb
    have hu := congrArg constantCoeff he
    simp at hu
  obtain ⟨W,hw,hm⟩ := Ideal.image_subset_nonunits_valuationSubring _
    (mt Ideal.span_singleton_eq_top.mp hn)
  have hs : W.valuation (f (param N)) < 1 :=
    W.mem_nonunits_iff.mp (hm ⟨d,Ideal.subset_span rfl,rfl⟩)
  have hb (x : N⸨X⸩) (hx : val N x ≤ 1) : W.valuation (f x) ≤ 1 := by
    obtain ⟨p,rfl⟩ := (integral_iff x).mp hx
    exact (W.valuation_le_one_iff _).mpr (hw ⟨p,rfl⟩)
  refine ⟨W,fun x => ⟨?_,hb x⟩⟩
  intro h
  by_contra! hx
  have h₁ : val N x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx
  have h₂ := hb _ ((Red.divisible rfl).mp (Red.small.mpr h₁))
  have hp := (map_ne_zero_iff f f.injective).mpr (param_ne N)
  rw [map_div₀,map_div₀,div_le_one₀ (W.valuation.pos_iff.mpr hp)] at h₂
  have ht := W.valuation.map_mul (f x⁻¹) (f x)
  rw [← map_mul,inv_mul_cancel₀ ((val N).ne_zero_iff.mp (zero_lt_one.trans hx).ne'),
    map_one,map_one] at ht
  exact (h₂.trans_lt hs).not_ge (ht.trans_le (mul_le_of_le_one_right zero_le h))

namespace AboveLaurent
variable {ν : Valuation E Γ} {f : N⸨X⸩ →+* E} (h : AboveLaurent ν f)
include h

theorem lt (x : N⸨X⸩) : ν (f x) < 1 ↔ val N x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have he := not_congr (h x⁻¹)
  rw [map_inv₀,map_inv₀,map_inv₀,not_le,not_le,
    one_lt_inv₀ (ν.pos_iff.mpr ((map_ne_zero_iff _ f.injective).mpr hx)),
    one_lt_inv₀ ((val N).pos_iff.mpr hx)] at he
  exact he

theorem eq (x y : N⸨X⸩) (he : val N x = val N y) : ν (f x) = ν (f y) := by
  by_cases hy : y = 0
  · rw [hy,map_zero] at he
    rw [(val N).zero_iff.mp he,hy]
  have hm : val N (x/y) = 1 := by rw [map_div₀,he,div_self ((val N).ne_zero_iff.mpr hy)]
  have hv := le_antisymm ((h _).mpr hm.le)
    (le_of_not_gt fun hc => hm.ge.not_gt ((h.lt _).mp hc))
  rw [map_div₀,map_div₀,div_eq_one_iff_eq (ν.ne_zero_iff.mpr
    ((map_ne_zero_iff _ f.injective).mpr hy))] at hv
  exact hv

theorem value (x : N⸨X⸩) : OnGrid ν (ν (f (param N)⁻¹)) (f x) := by
  intro hx
  obtain ⟨m,hm⟩ := grid x (fun h => hx (h ▸ map_zero _))
  refine ⟨-m,?_⟩
  rw [← map_zpow₀,← map_zpow₀]
  apply h.eq
  rw [map_zpow₀,map_inv₀,inv_zpow,zpow_neg,inv_inv,hm]

theorem pole : 1 < ν (f (param N)⁻¹) := by
  rw [map_inv₀,map_inv₀,one_lt_inv₀ (ν.pos_iff.mpr
    ((map_ne_zero_iff _ f.injective).mpr (param_ne N)))]
  exact (h.lt _).mpr (param_small N)

end AboveLaurent
end
end UnitDistance.Ihara.Series
