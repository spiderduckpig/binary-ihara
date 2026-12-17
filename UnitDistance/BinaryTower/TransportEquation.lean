module

public import UnitDistance.BinaryTower.CutRing
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Normalized equations for mixed-characteristic unit characters.

The parameter d is chosen so that πd = 2. Replacing √(1 + 2A)
by u + dw makes the coefficient of w exactly πu. The remaining
constant has one prescribed digit. The proof at precision four uses
two successive roots of 2. Precision eight is useful for the
elementary comparison via lifted orbit polynomials. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

variable {R : Type} [CommRing R]

structure Expansion (π d A b u c : R) : Prop where
  double : π*d = 2
  principal : π ∣ u-1
  constant : u^2 - (1+2*A) = d^2 * (π*b + π^2*c)

theorem four {π A a b e f : R} (hp : π^4 = 2)
    (ha : a^2 - A = 2*e) (hb : b^2 + a = 2*f) :
    Expansion π (π^3) A b (1+π^2*(a+π*b)) (e+π^2*f+π*a*b) := by
  refine ⟨by rw [← hp]; ring,⟨π*(a+π*b),by ring⟩,?_⟩
  rw [← hp] at ha hb
  calc
    _ = π^4 * ((a+π*b)^2 + π^2*(a+π*b) - A) := by
      rw [add_sq,← hp]
      ring
    _ = _ := by
      rw [add_sq a,← hp]
      linear_combination π^4*ha + π^6*hb

theorem eight {π A a b c e f g : R} (hp : π^8 = 2)
    (ha : a^2 - A = 2*e) (hb : b^2 + a = 2*f) (hc : c^2 + b = 2*g) :
    Expansion π (π^7) A c (1+π^4*(a+π^2*b+π^3*c))
      (e+π^4*f+π^6*g+π^2*a*b+π^3*(a+π^2*b)*c) := by
  refine ⟨by rw [← hp]; ring,⟨π^3*(a+π^2*b+π^3*c),by ring⟩,?_⟩
  rw [← hp] at ha hb hc
  calc
    _ = π^8 * ((a+π^2*b+π^3*c)^2 + π^4*(a+π^2*b+π^3*c) - A) := by
      rw [add_sq,← hp]
      ring
    _ = _ := by
      rw [add_sq (a+π^2*b),add_sq a,← hp]
      linear_combination π^8*ha + π^12*hb + π^14*hc

namespace Expansion

variable {π d A b u c : R}

theorem identity (h : Expansion π d A b u c) (w : R) :
    (u + d*w)^2 - (1+2*A) = d^2 * (w^2 + π*u*w + π*b + π^2*c) := by
  linear_combination h.constant - d*u*w*h.double

theorem map {S : Type} [CommRing S] (h : Expansion π d A b u c) (ι : R →+* S) :
    Expansion (ι π) (ι d) (ι A) (ι b) (ι u) (ι c) := by
  refine ⟨?_,?_,?_⟩
  · simpa [map_ofNat] using congrArg ι h.double
  · simpa using map_dvd ι h.principal
  · simpa [map_ofNat] using congrArg ι h.constant

theorem root [IsDomain R] (h : Expansion π d A b u c) (hd : d ≠ 0) (w : R) :
    (u + d*w)^2 = 1+2*A ↔ w^2 + π*u*w + π*b + π^2*c = 0 := by
  rw [← sub_eq_zero,h.identity,mul_eq_zero,or_iff_right (pow_ne_zero 2 hd)]

theorem coefficients (h : Expansion π d A b u c) :
    π^2 ∣ π*u - π ∧ π^2 ∣ (π*b + π^2*c) - π*b := by
  obtain ⟨e,he⟩ := h.principal
  exact ⟨⟨e,by linear_combination π*he⟩,⟨c,by ring⟩⟩

theorem eisenstein [IsDomain R] (hp : π ≠ 0) (hb : ¬ π ∣ b) :
    π ∣ π*b + π^2*c ∧ ¬ π^2 ∣ π*b + π^2*c := by
  refine ⟨⟨b+π*c,by ring⟩,?_⟩
  rintro ⟨z,hz⟩
  apply hb
  refine ⟨z-c,mul_left_cancel₀ hp ?_⟩
  linear_combination hz

theorem lift_error (h : Expansion π d A b u c) {w : R}
    (hw : π^2 ∣ w^2 + π*w + π*b) :
    (2:R)^2 ∣ (u+d*w)^2 - (1+2*A) := by
  obtain ⟨e,he⟩ := h.principal
  obtain ⟨k,hk⟩ := hw
  refine ⟨k+e*w+c,?_⟩
  rw [h.identity]
  calc
    _ = (π*d)^2 * (k+e*w+c) := by
      linear_combination d^2*hk + π*w*d^2*he
    _ = _ := by rw [h.double]

end Expansion

theorem regular (A w : R) :
    (1+2*w)^2 - (1+2*(2*A)) = (2:R)^2*(w^2+w-A) := by ring

theorem odd_class {u x : R} (hx : x^2 = u) (m : ℕ) :
    (x*u^m)^2 = u^(2*m+1) := by
  rw [mul_pow,hx,← pow_mul,pow_succ,Nat.mul_comm m 2,mul_comm]

theorem digit_power (A : R) (m : ℕ) :
    ∃ D : R, (1+2*A)^(2*m+1) = 1+2*(A+2*D) := by
  induction m with
  | zero => exact ⟨0,by ring⟩
  | succ m ih =>
    obtain ⟨D,hD⟩ := ih
    refine ⟨D+(1+2*(A+2*D))*(A+A^2),?_⟩
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega,pow_add,hD]
    ring

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
