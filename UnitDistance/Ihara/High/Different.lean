module

public import UnitDistance.Ihara.High.Limited
public import UnitDistance.Ihara.Different.Model

@[expose] public section

/-! # The different and trace tests at the two higher cuts

We retain the local field and the action of its Galois group. The only
input from Taylor expansion is the upper ramification cutoff.
-/

namespace UnitDistance.Ihara
open _root_.Ihara.Ram LaurentSeries BinaryTower.Slope.Coordinates
open BinaryTower.Ramification.Local
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

attribute [local instance] Different.algebra Different.finite Different.galois

variable (R E : Type) [Field R] [Field E] [Finite R] [Algebra (Laurent R) E]
    [FiniteDimensional (Laurent R) E] [IsGalois (Laurent R) E]
    {Z : High.Cut} (h : High.Limited (laurentBase R) (E := E) Z)

namespace Different

include h in
theorem highEstimate : Nonempty (Estimate R E ((Z.a : ℚ) / Z.b)) := by
  obtain ⟨T, _, hu, hc⟩ := h
  apply estimate_of_upper R E (by positivity) T hu
  simpa only [Rat.cast_div, Rat.cast_natCast] using hc

include h in
theorem highTraceBound_degree :
    TraceBound R⸨X⸩ (order R E)
      ((1 - 1 / (Module.finrank (Laurent R) E : ℚ)) * (1 + (Z.a : ℚ) / Z.b)) := by
  obtain ⟨D⟩ := highEstimate R E h
  exact traceBound_of_estimate R E (by positivity) D

include h in
theorem highTraceBound : TraceBound R⸨X⸩ (order R E) (1 + (Z.a : ℚ) / Z.b) := by
  obtain ⟨D⟩ := highEstimate R E h
  exact D.trace.enlarge D.strict.le

abbrev highModel : Sites.Model R where
  E := E
  P := Gal(E/Laurent R)
  σ := (gal R E).symm
  b := 1 + (Z.a : ℚ) / Z.b
  trace := highTraceBound R E h

@[simp] theorem highModel_apply (g : Gal(E/Laurent R)) (x : E) :
    (highModel R E h).σ g x = g x := rfl

@[simp] theorem highModel_cost : (highModel R E h).b = 1 + (Z.a : ℚ) / Z.b := rfl

end Different

namespace High

include h in
theorem traceBound : TraceBound R⸨X⸩ (order R E) (1 + (Z.a : ℚ) / Z.b) :=
  Different.highTraceBound R E h

abbrev model : Sites.Model R := Different.highModel R E h

end High
end
end UnitDistance.Ihara
