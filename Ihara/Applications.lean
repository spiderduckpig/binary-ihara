module

public import Ihara.Obstruction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The two numerical obstructions

Only rational arithmetic is reduced in the closed sign checks. The number of
places enters by sums of constants, so repeated copies of large powers never
have to be expanded in a 42-term sum.
-/

namespace Ihara

open Finset
noncomputable section
set_option autoImplicit false

namespace Binary

abbrev Site := Unit ⊕ (Fin 8 ⊕ Fin 8)

def degree : Site → ℕ := Sum.elim (fun _ => 3) (Sum.elim (fun _ => 8) (fun _ => 10))

def t : ℚ := 1/25

def H (d : ℕ) : ℚ := (1+t)^(d+1) * (1+t^2)^(d+1)

def charge (d : ℕ) : ℚ := (d:ℚ) * (1 - 1/2^(2*d))

theorem sum_degree (f : ℕ → ℚ) :
    (∑ v : Site, f (degree v)) = f 3 + (8*f 8 + 8*f 10) := by
  simp [Site, degree, Fintype.sum_sum_type, nsmul_eq_mul]

theorem sign : test 112 t (fun v => H (degree v)) < 0 := by
  unfold test
  rw [sum_degree (fun d => 1 - 1 / H d)]
  decide +kernel

theorem normalized_ratio :
    96 / (148 + ∑ v : Site, charge (degree v)) = (6291456 / 19329979 : ℚ) := by
  rw [sum_degree]
  decide +kernel

theorem improves : (49152 / 154187 : ℚ) < 6291456 / 19329979 := by decide +kernel

theorem obstruction_at_sites {G : Type*} [Group G] [Fintype G]
    {P : Site → Type*} [∀ v, Group (P v)] [∀ v, Fintype (P v)] (f : ∀ v, P v →* G)
    (h : ∀ v, H (degree v) ≤ hilbert (ZMod 2) (P v) t) :
    ∃ n, z (ZMod 2) (MonoidHom.id G) n + 112 * dim (ZMod 2) G n <
      ∑ v, z (ZMod 2) (f v) n := by
  have ht : 0 < t := by decide +kernel
  exact deficit (ZMod 2) f 112 ht (by decide +kernel) (fun v => H (degree v))
    (fun _ => by unfold H; positivity) h sign.le

end Binary

namespace Ternary

abbrev Site := Fin 21 ⊕ Fin 21

def start : Site → ℕ := Sum.elim (fun _ => 3) (fun _ => 4)

def t : ℚ := 89/5000

def second (s : ℕ) : ℕ := 16 + 28 + 8*(8-s)

def H (s : ℕ) : ℚ := (1+t+t^2)^17 * (1+t^2+t^4)^(second s)

def charge (s : ℕ) : ℚ := 4 * (3 + 1/3^s)

theorem sum_start (f : ℕ → ℚ) :
    (∑ v : Site, f (start v)) = 21*f 3 + 21*f 4 := by
  simp [Site, start, Fintype.sum_sum_type, nsmul_eq_mul]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem sign : test 608 t (fun v => H (start v)) < 0 := by
  unfold test
  rw [sum_start (fun s => 1 - 1 / H s)]
  decide +kernel

theorem normalized_ratio :
    567 / (600 + ∑ v : Site, charge (start v)) = (15309 / 29920 : ℚ) := by
  rw [sum_start]
  decide +kernel

theorem over_half : (1/2 : ℚ) < 15309 / 29920 := by decide +kernel

theorem obstruction_at_sites {G : Type*} [Group G] [Fintype G]
    {P : Site → Type*} [∀ v, Group (P v)] [∀ v, Fintype (P v)] (f : ∀ v, P v →* G)
    (h : ∀ v, H (start v) ≤ hilbert (ZMod 3) (P v) t) :
    ∃ n, z (ZMod 3) (MonoidHom.id G) n + 608 * dim (ZMod 3) G n <
      ∑ v, z (ZMod 3) (f v) n := by
  have ht : 0 < t := by decide +kernel
  exact deficit (ZMod 3) f 608 ht (by decide +kernel) (fun v => H (start v))
    (fun _ => by unfold H; positivity) h sign.le

end Ternary
end
end Ihara
