module

public import UnitDistance.Ihara.Eight.Recurrence.Flags
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The first twenty-two directions in the side ideals

The initial six directions use only b and a². Each successive group
uses one more of the available iterated commutators. Once two elements
belong to a graded left ideal, so does their commutator.
-/
namespace UnitDistance.Ihara.Eight.Masks
open Three
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
    {F U : Flag K B} {x y : B} {i j : ℕ}

theorem sq (hu : Valid F U) (hl : Left F U) (hx : x ∈ U i) :
    x^2 ∈ U (i+i) := by
  rw [pow_two]
  exact hl (hu.le i hx) hx

theorem comm (hu : Valid F U) (hl : Left F U) (hx : x ∈ U i) (hy : y ∈ U j) :
    bracket x y ∈ U (i+j) := by
  have h : y*x ∈ U (j+i) := hl (hu.le j hy) hx
  rw [Nat.add_comm j i] at h
  exact (U _).sub_mem (hl (hu.le i hx) hy) h

theorem directions (hu : Valid F U) (hl : Left F U) {v : ℕ} {a b c d e : B}
    (hb : b ∈ U 1) (ha : a^2 ∈ U 2)
    (hc : 1 ≤ v → bracket a (c^2) ∈ U 3)
    (hd : 2 ≤ v → bracket a (bracket c (d^2)) ∈ U 4)
    (he : 3 ≤ v → bracket a (bracket c (bracket d (e^2))) ∈ U 5)
    (i : ℕ) (hi : i < Eight.count v) : slot a b c d e i ∈ U (degree i) := by
  have hb' : b^2 ∈ U 2 := sq hu hl hb
  have hz : bracket (a^2) b ∈ U 3 := comm hu hl ha hb
  have hw : bracket (a^2) (b^2) ∈ U 4 := comm hu hl ha hb'
  unfold Eight.count at hi
  have hi' : i < 22 := by omega
  interval_cases i
  · exact hb
  · exact ha
  · exact hb'
  · exact hz
  · exact hw
  · exact sq hu hl hw
  · exact hc (by omega)
  · exact comm hu hl (hc (by omega)) hb
  · exact comm hu hl (hc (by omega)) hb'
  · exact comm hu hl (hc (by omega)) hz
  · exact comm hu hl (hc (by omega)) hw
  · exact comm hu hl hb (comm hu hl (hc (by omega)) hw)
  · exact hd (by omega)
  · exact comm hu hl (hd (by omega)) hb
  · exact comm hu hl (hd (by omega)) hb'
  · exact comm hu hl (hd (by omega)) hz
  · exact comm hu hl (hd (by omega)) hw
  · exact comm hu hl (hd (by omega)) (comm hu hl (hc (by omega)) hb)
  · exact he (by omega)
  · exact comm hu hl (he (by omega)) hb
  · exact comm hu hl (he (by omega)) hb'
  · exact comm hu hl (he (by omega)) hz

theorem left_side (hf : Ranks.Filtered F) (z : ℕ → B) (v : ℕ) :
    Left F (side F z v) := by
  intro i j x y hx hy
  have h : side F z v ≤ fun n => (side F z v (i+n)).comap (LinearMap.mulLeft K x) := by
    refine iSup₂_le fun m hm n w hw => ?_
    exact Recurrence.iter_le_side F z hm (i+n) (left_ideal hf _ _ hx hw)
  exact h j hy

theorem generator (hf : Ranks.Filtered F) (d : ℕ) (x : B) : x ∈ ideal F d x d := by
  have h1 : (1 : B) ∈ F 0 := by rw [hf.whole]; trivial
  simpa only [one_mul,zero_add] using mul_mem_right F d x h1

theorem side_generator (hf : Ranks.Filtered F) (z : ℕ → B) (v m : ℕ)
    (hm : m ≤ min v 3) :
    iter z v m ∈ (side F z v ⊔ ideal F 1 (z (v+1))) (m+2) :=
  Submodule.mem_sup_left (Recurrence.iter_le_side F z hm _ (generator hf _ _))

end
end UnitDistance.Ihara.Eight.Masks
