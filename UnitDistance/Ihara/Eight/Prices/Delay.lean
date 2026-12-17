module

public import UnitDistance.Ihara.Eight.Prices.Basic

@[expose] public section

/-! Complementary dimensions for a finite number of discounts. A companion
gets the same complement twice just before the permanent kernel. The final
term accounts for truncating even the permanent discount at delay N. -/

namespace UnitDistance.Ihara.Eight.Prices
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

def stage (k q : ℕ) : ℕ :=
  if k = 0 then 1 else if q ≤ k then q else if q = k+1 then k else k+1

def bonus (k : ℕ) : ℕ := if k = 0 then 1 else 0

theorem stage_pos {k q : ℕ} (hq : 1 ≤ q) : 1 ≤ stage k q := by
  unfold stage
  split_ifs <;> omega

theorem stage_le (k q : ℕ) : stage k q ≤ k+1 := by
  unfold stage
  split_ifs <;> omega

theorem stage_le_q {k q : ℕ} (hq : 1 ≤ q) : stage k q ≤ q := by
  unfold stage
  split_ifs <;> omega

def discounted (x : ℚ) (N k : ℕ) : ℚ :=
  1 - (1-x)*(∑ q ∈ range N, x^q * (1-η x (stage k (q+1))))

/-- The extra saving at the first delay of a terminal row. -/
def terminalGain (x : ℚ) : ℚ := x*(1-x)*(1/h x-1/A x)

def capped (x : ℚ) (N k : ℕ) : ℚ :=
  x^(bonus k)*discounted x N k - if k=0 ∧ 0<N then terminalGain x else 0

theorem geometric (x : ℚ) (n : ℕ) : (1-x)*(∑ q ∈ range n, x^q) = 1-x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem telescope (x : ℚ) (k : ℕ) :
    (1-x)*(∑ q ∈ range k, x^q * η x (q+1)) + x^k * η x (k+1) =
      1/h x + ∑ v ∈ range k, x^(2*v+2)/H x v := by
  induction k with
  | zero => simp [η_one]
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, η_step, ← add_assoc (1/h x), ← ih,
      show 2*k+2 = (k+1)+(k+1) by omega, pow_add x (k+1) (k+1),
      pow_succ x k]
    ring

/-- Section 10's weighted average, with the special two-delay step. -/
theorem average (x : ℚ) (k : ℕ) :
    (1-x)*(∑ q ∈ range k, x^q * η x (q+1)) +
      (x^k-x^(k+2))*η x (k+1) + x^(k+2)*η x (k+2) = u x (k+1) := by
  rw [u_succ, ← telescope, η_step, show 2*k+3 = (k+2)+(k+1) by omega,
    pow_add x (k+2) (k+1)]
  ring

private def avg (x : ℚ) (N k : ℕ) : ℚ :=
  (1-x)*(∑ q ∈ range N, x^q * η x (stage k (q+1)))

private theorem avg_succ (x : ℚ) (N k : ℕ) :
    avg x (N+1) k = avg x N k + (1-x)*(x^N * η x (stage k (N+1))) := by
  rw [avg, avg, sum_range_succ, mul_add]

private theorem avg_eq (x : ℚ) (N k : ℕ) :
    discounted x N k = x^N + avg x N k := by
  unfold discounted avg
  simp_rw [mul_sub, mul_one]
  rw [sum_sub_distrib, mul_sub, geometric]
  ring

private theorem base (x : ℚ) (k : ℕ) :
    avg x (k+2) (k+1) + x^(k+2)*η x (k+2) = u x (k+1) := by
  have he : avg x k (k+1) = (1-x)*(∑ q ∈ range k, x^q * η x (q+1)) := by
    unfold avg
    congr 1
    apply sum_congr rfl
    intro q hq
    rw [show stage (k+1) (q+1) = q+1 by
      have hle : q+1 ≤ k+1 := Nat.succ_le_succ (mem_range.mp hq).le
      rw [stage, ite_eq_right (Nat.succ_ne_zero _), ite_eq_left hle]]
  rw [avg_succ, avg_succ, he, ← average,
    show stage (k+1) (k+1) = k+1 by simp [stage],
    show stage (k+1) (k+2) = k+1 by simp [stage], pow_succ, pow_succ]
  ring

private theorem avg_tail (x : ℚ) (k : ℕ) {N : ℕ} (hn : k+2 ≤ N) :
    avg x N (k+1) + x^N * η x (k+2) = u x (k+1) := by
  induction N, hn using Nat.le_induction with
  | base => exact base x k
  | succ n hn ih =>
    rw [avg_succ, show stage (k+1) (n+1) = k+2 by
      have h1 : ¬n+1 ≤ k+1 := by omega
      have h2 : n+1 ≠ k+1+1 := by omega
      rw [stage, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right h1, ite_eq_right h2], pow_succ]
    linear_combination ih

theorem capped_eq (x : ℚ) {N k : ℕ} (hn : k < N) :
    capped x N k = u x k + x^(N+bonus k)*(1-η x (k+1)) := by
  rw [capped, avg_eq]
  cases k with
  | zero =>
    have he : avg x N 0 = (1-x^N)*η x 1 := by
      simp only [avg,stage,ite_true,← sum_mul, ← mul_assoc, geometric]
    rw [he, u_zero, show bonus 0 = 1 by rfl, pow_succ x N, pow_one, η_one,
      ite_eq_left (And.intro rfl hn), terminalGain]
    ring
  | succ k =>
    rw [ite_eq_right (show ¬(k+1=0 ∧ 0<N) by omega), sub_zero,
      show bonus (k+1) = 0 by simp [bonus], add_zero, pow_zero, one_mul,
      ← avg_tail x k hn]
    ring

/-- The number of finite steps for positive k. At k = 0 use the separate
one-step estimate in companion_zero_le. -/
def steps (k : ℕ) : ℕ := if k = 0 then 0 else k+1

theorem stage_eq {k q : ℕ} (hq : q < steps k) :
    stage k (q+1) = min (q+1) k := by
  have hk : k ≠ 0 := by
    intro he
    simp [steps, he] at hq
  rw [steps, ite_eq_right hk] at hq
  rw [stage, ite_eq_right hk]
  split_ifs <;> omega

theorem exact_average (x : ℚ) {k : ℕ} (hk : 0 < k) :
    x^(bonus k)*(discounted x (steps k) k - x^(steps k)*(1-η x (k+1))) = u x k := by
  have hn : k < steps k := by simp [steps, hk.ne']
  have he := capped_eq x hn
  rw [capped, ite_eq_right (show ¬(k=0 ∧ 0<steps k) by omega), sub_zero] at he
  rw [mul_sub, ← mul_assoc, ← pow_add, add_comm (bonus _), he]
  ring

/-- Apply the chain estimates at the finitely many delays and once at the
permanent tail. Here b is the full Hilbert series. -/
theorem companion_le {x b M : ℚ} {A : ℕ → ℚ} {d k : ℕ}
    (hx : 0 < x) (hx' : x < 1) (hk : 0 < k)
    (hA : ∀ q < steps k, (1-η x (stage k (q+1))) * b ≤ A (q+1))
    (hM : (1-η x (k+1))*b ≤ M) :
    x^(d+bonus k)*(b-(1-x)*(∑ q ∈ range (steps k), x^q * A (q+1))-x^(steps k)*M) ≤
      x^d * u x k * b := by
  have hs : (∑ q ∈ range (steps k), x^q * (1-η x (stage k (q+1)))) * b ≤
      ∑ q ∈ range (steps k), x^q * A (q+1) := by
    rw [sum_mul]
    apply sum_le_sum
    intro q hq
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA q (mem_range.mp hq)) (pow_nonneg hx.le _)
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hx'.le)) b)
      (mul_le_mul_of_nonneg_left hM (pow_nonneg hx.le _))) (pow_nonneg hx.le _)) ?_
  rw [← exact_average x hk, discounted, pow_add]
  exact le_of_eq (by ring)

/-- At the last companion the first delay uses both adjacent letters.
The permanent kernel uses the first letter alone. -/
theorem companion_zero_le {x b M : ℚ} {A : ℕ → ℚ} {d : ℕ}
    (hx : 0 < x) (hx' : x < 1) (hA : (1-1/Prices.A x)*b ≤ A 1)
    (hM : (1-1/h x)*b ≤ M) :
    x^(d+1)*(b-(1-x)*(∑ q ∈ range 1, x^q * A (q+1))-x^1*M) ≤
      x^d * u x 0 * b := by
  rw [sum_range_one, pow_zero, one_mul, Nat.zero_add]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hx'.le)) b)
      (mul_le_mul_of_nonneg_left hM (pow_nonneg hx.le _))) (pow_nonneg hx.le _)) ?_
  rw [u_zero, pow_succ x d]
  exact le_of_eq (by ring)

theorem terminalGain_eq (x : ℚ) : terminalGain x = x/h x-u x 0 := by
  rw [terminalGain, u_zero]
  ring

theorem terminalGain_pos : 0 < terminalGain t := by decide +kernel

/-- The first discount alone suffices at an anchor. -/
theorem anchor_le {x b M : ℚ} {d : ℕ} (hx : 0 < x) (hx' : x < 1)
    (hM : (x^3/h x)*b ≤ M) :
    x^d*(b-(1-x)*(∑ q ∈ range 1, x^q*M)) ≤ x^d * cstar x * b := by
  rw [sum_range_one, pow_zero, one_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr hx'.le)) b)
    (pow_nonneg hx.le _)) ?_
  rw [cstar]
  exact le_of_eq (by ring)

theorem anchor_sum_le {x b : ℚ} {A : ℕ → ℚ} {d : ℕ} (hx : 0 < x) (hx' : x < 1)
    (hA : (x^3/h x)*b ≤ A 1) :
    x^d*(b-(1-x)*(∑ q ∈ range 1, x^q*A (q+1))) ≤ x^d * cstar x * b := by
  simpa only [sum_range_one, Nat.zero_add] using anchor_le (d:=d) hx hx' hA

end UnitDistance.Ihara.Eight.Prices
