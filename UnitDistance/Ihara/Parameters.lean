module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Numerical inputs for the binary criterion

The comparison is rational throughout. The controls distinguish the saving
from the nontrivial unramified action and the one saved split constraint.
-/
namespace UnitDistance.Ihara
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def t : ℚ := 1/25
def localH (f : ℕ) : ℚ := (1+t)^(f+1) * (1+t^2)^(f+1)
def abelianH (f : ℕ) : ℚ := (1+t+t^2+t^3) * (1+t)^f
def sumAtSites (a : ℕ → ℚ) : ℚ := a 3 + 8 * a 8 + 8 * a 10
def budget (n : ℕ) (h : ℕ → ℚ) : ℚ :=
  1 + (n:ℚ)*t - sumAtSites (fun f => 1 - (h f)⁻¹)

def contribution (f : ℕ) : ℚ := (f:ℚ) * (1 - 1/2^(2*f))
def genusSlope : ℚ := 148 + sumAtSites contribution
def target : ℚ := 6291456/19329979
def comparison : ℚ := 49152/154187

theorem t_pos : 0 < t := by decide +kernel
theorem t_lt : t < 1 := by decide +kernel
theorem localH_pos (f : ℕ) : 0 < localH f := by
  have := t_pos
  unfold localH
  positivity

theorem sign :
    -(24186697361/10^12) < budget 112 localH ∧
    budget 112 localH < -(24186697360/10^12) := by decide +kernel

theorem fails_extra : 0 < budget 113 localH := by decide +kernel

theorem fails_trivial :
    133499928281/10^12 < budget 112 abelianH ∧
    budget 112 abelianH < 133499928282/10^12 := by decide +kernel

theorem fails_quadratic (x : ℝ) : 0 < 1 - 52*x + 881*x^2 := by
  nlinarith [sq_nonneg (881*x - 26)]

theorem slope_eq : genusSlope = 19329979/65536 := by decide +kernel
theorem slope_gt : 148 < genusSlope := by decide +kernel
theorem ratio_eq : 96 / genusSlope = target := by decide +kernel
theorem ratio_gt : comparison < 96/295 ∧ 96/295 < target := by decide +kernel
theorem target_floor : 325476608122/10^12 < target ∧ target < 325476608123/10^12 :=
  by decide +kernel

/-- One cubic place, eight degree-eight places, eight degree-ten places. -/
abbrev Site := Unit ⊕ (Fin 8 ⊕ Fin 8)
def degree : Site → ℕ := Sum.elim (fun _ => 3) (Sum.elim (fun _ => 8) (fun _ => 10))

theorem site_count : Fintype.card Site + 96 - 1 = 112 := by simp [Site]

theorem sum_sites (a : ℕ → ℚ) : ∑ i : Site, a (degree i) = sumAtSites a := by
  simp [Site,degree,sumAtSites,add_assoc]

theorem criterion :
    1 + (112:ℝ) * (t:ℝ) < ∑ i : Site, (1 - (localH (degree i) : ℝ)⁻¹) := by
  have h : budget 112 localH < 0 := sign.2.trans (by norm_num)
  unfold budget at h
  rw [← sum_sites,sub_neg] at h
  exact_mod_cast h

end UnitDistance.Ihara
