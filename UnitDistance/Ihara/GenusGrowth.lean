module

public import UnitDistance.Ihara.Target
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# Summing the genus recurrence

Only the 17 sites with positive inertia enter this calculation.
At a quadratic step the loss of total residue degree is exactly the
dimension of the extra summand of principal parts.
-/

namespace UnitDistance.Ihara.Growth
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

structure Branch where
  e : ℕ
  f : ℕ
  positive : 0 < e

def volume : List Branch → ℕ
  | [] => 0
  | b :: bs => b.e * b.f + volume bs

def residue : List Branch → ℕ
  | [] => 0
  | b :: bs => b.f + residue bs

/-- The last argument counts residue degrees on the old ramified branches. -/
inductive Step : List Branch → List Branch → ℕ → Prop
  | nil : Step [] [] 0
  | split {s t r} (b : Branch) (tail : Step s t r) :
      Step (b :: s) (b :: b :: t) r
  | inert {s t r} (b : Branch) (tail : Step s t r) :
      Step (b :: s) ({b with f := 2*b.f} :: t) r
  | ram {s t r} (b : Branch) (tail : Step s t r) :
      Step (b :: s) (⟨2*b.e,b.f,Nat.mul_pos (by decide) b.positive⟩ :: t) (b.f+r)

theorem Step.balance {s t r} (h : Step s t r) :
    volume t = 2 * volume s ∧ residue t + r = 2 * residue s := by
  induction h with
  | nil => simp [volume,residue]
  | split b _ ih =>
    simp only [volume,residue,ih.left]
    constructor
    · ring
    · omega
  | inert b _ ih =>
    simp only [volume,residue,ih.left]
    constructor
    · ring
    · omega
  | ram b _ ih =>
    simp only [volume,residue,ih.left]
    constructor
    · ring
    · omega

theorem residue_le (s : List Branch) : residue s ≤ volume s := by
  induction s with
  | nil => exact le_rfl
  | cons b s ih =>
    exact Nat.add_le_add (Nat.le_mul_of_pos_left b.f b.positive) ih

theorem volume_le {s : List Branch} {u : ℕ} (h : ∀ b ∈ s, b.e ≤ u) :
    volume s ≤ u * residue s := by
  induction s with
  | nil => simp [volume,residue]
  | cons b s ih =>
    rw [volume,residue,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (h b (by simp)))
      (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

abbrev Profile := Site → List Branch

def base : Profile := fun i => [⟨1,degree i,by decide⟩]

/-- Numerical data produced by any tower of the local quadratic steps.
No terminal inertia bound is needed until the last layer. -/
inductive Layer : ℕ → ℕ → Profile → Prop
  | start : Layer 1 149 base
  | double {n g g' : ℕ} {s t : Profile} (r : Site → ℕ)
      (previous : Layer n g s)
      (localSteps : ∀ i, Step (s i) (t i) (r i))
      (index : g' + 1 = 2*g + ∑ i, r i) :
      Layer (2*n) g' t

theorem degree_sum : ∑ i : Site, degree i = 147 := by
  simp [Site,degree]

variable {n g : ℕ} {s : Profile}

theorem Layer.cover (h : Layer n g s) (i : Site) : volume (s i) = n * degree i := by
  induction h with
  | start => simp [base,volume]
  | double r _ steps _ ih =>
    rw [(steps i).balance.left,ih,Nat.mul_assoc]

theorem Layer.invariant (h : Layer n g s) : g + ∑ i, residue (s i) = 1 + 295*n := by
  induction h with
  | start => simp [base,residue,degree]
  | @double n g g' s t r _ steps index ih =>
    have he : (∑ i, residue (t i)) + ∑ i, r i = 2 * ∑ i, residue (s i) := by
      rw [← sum_add_distrib,mul_sum]
      exact sum_congr rfl (fun i _ => (steps i).balance.right)
    omega

theorem Layer.lower (h : Layer n g s) : 1 + 148*n ≤ g := by
  have he := h.invariant
  have hh : (∑ i, residue (s i)) ≤ n * ∑ i : Site, degree i := by
    rw [mul_sum]
    exact sum_le_sum (fun i _ => (residue_le _).trans_eq (h.cover i))
  rw [degree_sum] at hh
  omega

def Capped (s : Profile) : Prop := ∀ i, ∀ b ∈ s i, b.e ≤ 2^(2*degree i)

theorem saving : sumAtSites (fun f => (f:ℚ) / 2^(2*f)) = 295-genusSlope := by
  decide +kernel

theorem Layer.upper (h : Layer n g s) (hc : Capped s) :
    (g:ℚ) ≤ 1 + (n:ℚ) * genusSlope := by
  have hp (i : Site) :
      (n:ℚ) * ((degree i:ℚ) / 2^(2*degree i)) ≤ (residue (s i):ℚ) := by
    have hv := volume_le (hc i)
    rw [h.cover,mul_comm (2^_)] at hv
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact_mod_cast hv
  have hh := sum_le_sum (s := (univ : Finset Site)) (fun i _ => hp i)
  rw [← mul_sum, sum_sites (fun f => (f:ℚ) / 2^(2*f)),saving] at hh
  have he : (g:ℚ) + ∑ i, (residue (s i):ℚ) = 1 + 295*(n:ℚ) := by
    exact_mod_cast h.invariant
  linarith

theorem ihara_of_covers
    (h : ∀ m : ℕ, ∃ n g : ℕ, ∃ s : Profile,
      m ≤ n ∧ Layer n g s ∧ Capped s ∧ Curve.HasCurve g (96*n)) :
    ((target : ℝ) : EReal) ≤ Curve.ihara := by
  apply Curve.from_layers
  intro m
  obtain ⟨n,g,s,hn,hl,hc,hw⟩ := h m
  have hlow := hl.lower
  exact ⟨n,g,hn,by omega,by exact_mod_cast hl.upper hc,hw⟩

end UnitDistance.Ihara.Growth
