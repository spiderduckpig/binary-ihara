module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Tactic

@[expose] public section

/-!
# The binary relation series

For a cutoff a/b in (1, 5/3), each j ≥ 1 contributes the weight
t^popcount(m) of the odd integer in (a·2^j/b, a·(2^j+1)/b], if present.
The shift by a binary period preserves inclusion and adds a fixed number
of bits. The finite price below sums the entire nonintegral series.
The separate square relation is excluded.
-/

namespace UnitDistance.BinaryTower
set_option autoImplicit false
set_option maxHeartbeats 1600000

def ones (n : ℕ) : ℕ := (Nat.digits 2 n).sum

theorem ones_step (n : ℕ) : ones n = n % 2 + ones (n / 2) := by
  by_cases h : n = 0
  · simp [h, ones]
  · unfold ones
    rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero h), List.sum_cons]

/-- Concatenation of binary expansions, including low blocks with leading zeros. -/
theorem ones_block (j x y : ℕ) (hx : x < 2 ^ j) :
    ones (x + 2 ^ j * y) = ones x + ones y := by
  induction j generalizing x with
  | zero =>
    rw [pow_zero] at hx
    simp [show x = 0 by omega, ones]
  | succ j ih =>
    rw [pow_succ] at hx ⊢
    have he : 2 ^ j * 2 * y = 2 ^ j * y * 2 := by ring
    rw [he, ones_step, show (x + 2 ^ j * y * 2) % 2 = x % 2 by omega,
      show (x + 2 ^ j * y * 2) / 2 = x / 2 + 2 ^ j * y by omega,
      ih _ (by omega), ← add_assoc]
    exact congrArg (· + ones y) (ones_step x).symm

structure Cut where
  a : ℕ
  b : ℕ
  period : ℕ
  jump : ℕ
  gain : ℕ
  den : 0 < b
  lo : b < a
  hi : 3 * a < 5 * b
  len : 0 < period
  cycle : a * 2 ^ period = a + b * jump
  bits : ones (jump + 1) = gain + 1
  gain_pos : 0 < gain

namespace Cut
variable (C : Cut)

/-- Least odd integer strictly above a k / b. -/
def first (k : ℕ) : ℕ := 2 * ((C.a * k + C.b) / (2 * C.b)) + 1

theorem first_spec (k : ℕ) :
    C.first k % 2 = 1 ∧ C.a * k < C.b * C.first k ∧
      C.b * C.first k ≤ C.a * k + 2 * C.b := by
  have hb := C.den
  have h := Nat.mod_add_div (C.a * k + C.b) (2 * C.b)
  have hl := Nat.mod_lt (C.a * k + C.b) (by omega : 0 < 2 * C.b)
  have he : C.b * C.first k = 2 * C.b * ((C.a * k + C.b) / (2 * C.b)) + C.b := by
    unfold first
    ring
  unfold first at he ⊢
  omega

theorem first_unique (k m : ℕ) (hm : m % 2 = 1)
    (h₁ : C.a * k < C.b * m) (h₂ : C.b * m ≤ C.a * k + 2 * C.b) :
    C.first k = m := by
  obtain ⟨ho, hl, hh⟩ := C.first_spec k
  by_contra hn
  rcases (show C.first k + 2 ≤ m ∨ m + 2 ≤ C.first k by omega) with hx | hx
  · have := Nat.mul_le_mul_left C.b hx
    rw [Nat.mul_add, Nat.mul_comm C.b 2] at this
    omega
  · have := Nat.mul_le_mul_left C.b hx
    rw [Nat.mul_add, Nat.mul_comm C.b 2] at this
    omega

theorem admissible (k m : ℕ) :
    (m % 2 = 1 ∧ C.a * k < C.b * m ∧ C.b * m ≤ C.a * (k+1)) ↔
      (m = C.first k ∧ C.b * C.first k ≤ C.a * (k+1)) := by
  constructor
  · rintro ⟨h, h₁, h₂⟩
    have hx := C.hi
    have he := C.first_unique k m h h₁ (by rw [Nat.mul_succ] at h₂; omega)
    exact ⟨he.symm, he.symm ▸ h₂⟩
  · rintro ⟨rfl,h⟩
    exact ⟨(C.first_spec k).1, (C.first_spec k).2.1, h⟩

theorem kept_bounds (k : ℕ) (hk : 2 ≤ k) (h : C.b * C.first k ≤ C.a * (k+1)) :
    k < C.first k ∧ C.first k < 2*k := by
  have hb := C.den
  have ha := C.lo
  have ht := C.hi
  have hs := C.first_spec k
  have h₁ : C.b * k < C.b * C.first k :=
    (Nat.mul_le_mul_right k (show C.b ≤ C.a by omega)).trans_lt hs.2.1
  have h₂ : C.b * (3 * C.first k) < C.b * (5 * (k + 1)) := by
    calc
      _ = 3 * (C.b * C.first k) := by ring
      _ ≤ 3 * (C.a * (k+1)) := Nat.mul_le_mul_left 3 h
      _ = 3 * C.a * (k+1) := by ring
      _ < 5 * C.b * (k+1) := Nat.mul_lt_mul_of_pos_right ht (by omega)
      _ = _ := by ring
  have h₃ := lt_of_mul_lt_mul_left h₂ (Nat.zero_le C.b)
  exact ⟨lt_of_mul_lt_mul_left h₁ (Nat.zero_le C.b), by omega⟩

theorem first_shift (k : ℕ) (hk : k % 2 = 0) :
    C.first (k * 2 ^ C.period) = C.first k + k * C.jump := by
  have he : C.a * (k * 2 ^ C.period) = C.a * k + C.b * (k * C.jump) := by
    rw [show C.a * (k * 2 ^ C.period) = C.a * 2 ^ C.period * k by ring, C.cycle]
    ring
  obtain ⟨ho, hl, hu⟩ := C.first_spec k
  apply C.first_unique
  · simp [Nat.add_mod, Nat.mul_mod, ho, hk]
  · rw [he, Nat.mul_add]
    omega
  · rw [he, Nat.mul_add]
    omega

/-- The argument n indexes the nonintegral equations starting at j = n+1. -/
def weight (t : ℚ) (n : ℕ) : ℚ :=
  let k := 2^(n+1)
  if C.b * C.first k ≤ C.a * (k+1) then t ^ ones (C.first k) else 0

theorem weight_shift (t : ℚ) (n : ℕ) :
    C.weight t (n + C.period) = (t ^ C.gain) * C.weight t n := by
  let k := 2^(n+1)
  have hk : k % 2 = 0 := by simp [k, pow_succ]
  have hk₂ : 2 ≤ k := by
    have : 0 < 2^n := by positivity
    unfold k
    rw [pow_succ]
    omega
  have hp : 2 ^ (n+C.period+1) = k * 2^C.period := by
    rw [show n+C.period+1 = n+1+C.period by omega, pow_add]
  have he : C.a * (k * 2 ^ C.period + 1) = C.a * (k+1) + C.b * (k*C.jump) := by
    calc
      _ = C.a * 2 ^ C.period * k + C.a := by ring
      _ = _ := by rw [C.cycle]; ring
  unfold weight
  simp only [hp, C.first_shift k hk, he, Nat.mul_add C.b (C.first k), Nat.add_le_add_iff_right]
  change (if C.b * C.first k ≤ C.a * (k+1) then t ^ ones (C.first k + k*C.jump) else 0) =
    t^C.gain * (if C.b * C.first k ≤ C.a * (k+1) then t ^ ones (C.first k) else 0)
  split
  next h =>
    obtain ⟨hl,hu⟩ := C.kept_bounds k hk₂ h
    let x := C.first k - k
    have hx : x < 2^(n+1) := by change x < k; unfold x; omega
    have h₁ := ones_block (n+1) x 1 hx
    have h₂ := ones_block (n+1) x (C.jump+1) hx
    rw [show x + 2^(n+1)*1 = C.first k by change x+k*1 = _; unfold x; omega,
      show ones 1 = 1 by decide +kernel] at h₁
    rw [show x + 2^(n+1)*(C.jump+1) = C.first k + k*C.jump by
      change x+k*(C.jump+1) = _
      rw [Nat.mul_succ]
      unfold x
      omega, C.bits] at h₂
    rw [show ones (C.first k + k*C.jump) = C.gain + ones (C.first k) by omega, pow_add]
  next => simp

def firstSum (C : Cut) (t : ℚ) : ℕ → ℚ
  | 0 => 0
  | m+1 => firstSum C t m + C.weight t m

theorem firstSum_eq (t : ℚ) (m : ℕ) :
    C.firstSum t m = ∑ i : Fin m, C.weight t i := by
  induction m with
  | zero => simp [firstSum]
  | succ m ih => simp [firstSum, Fin.sum_univ_castSucc, ih]

def total (t : ℚ) : ℚ := C.firstSum t C.period / (1-t^C.gain)

theorem all_terms {t : ℚ} (h0 : 0 < t) (h1 : t < 1) :
    HasSum (fun n : ℕ => (C.weight t n : ℝ)) (C.total t : ℝ) := by
  let : NeZero C.period := ⟨C.len.ne'⟩
  let r : ℝ := (t:ℝ)^C.gain
  have h₀ : 0 < (t:ℝ) := by exact_mod_cast h0
  have h₁ : (t:ℝ) < 1 := by exact_mod_cast h1
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : r < 1 := pow_lt_one₀ h₀.le h₁ C.gain_pos.ne'
  have ha := hasSum_geometric_of_lt_one hr hs
  have hb := hasSum_fintype (fun i : Fin C.period => (C.weight t i : ℝ))
  have hw (i : Fin C.period) : 0 ≤ (C.weight t i : ℝ) := by
    unfold weight
    dsimp
    split <;> push_cast <;> positivity
  have h := ha.mul hb (ha.summable.mul_of_nonneg hb.summable
    (fun i => pow_nonneg hr i) hw)
  have ho (u v : ℕ) : (C.weight t (u*C.period+v) : ℝ) = r^u * (C.weight t v : ℝ) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [show (u+1)*C.period+v = (u*C.period+v)+C.period by ring, C.weight_shift]
      push_cast
      rw [ih, pow_succ]
      unfold r
      ring
  apply (Nat.divModEquiv C.period).symm.hasSum_iff.mp
  simp only [Function.comp_def, Nat.divModEquiv_symm_apply, ho]
  unfold total
  rw [C.firstSum_eq]
  push_cast
  rw [div_eq_mul_inv, mul_comm]
  exact h

end Cut

def cutA : Cut where
  a := 134
  b := 87
  period := 28
  jump := 413452310
  gain := 11
  den := by decide
  lo := by decide
  hi := by decide
  len := by decide
  cycle := by decide +kernel
  bits := by decide +kernel
  gain_pos := by decide

def cutB : Cut where
  a := 184
  b := 117
  period := 12
  jump := 6440
  gain := 5
  den := by decide
  lo := by decide
  hi := by decide
  len := by decide
  cycle := by decide +kernel
  bits := by decide +kernel
  gain_pos := by decide

def test : ℚ := 1579/10000

theorem price_series_A :
    HasSum (fun n : ℕ => (cutA.weight test n : ℝ)) (cutA.total test : ℝ) :=
  cutA.all_terms (by decide +kernel) (by decide +kernel)

theorem price_series_B :
    HasSum (fun n : ℕ => (cutB.weight test n : ℝ)) (cutB.total test : ℝ) :=
  cutB.all_terms (by decide +kernel) (by decide +kernel)

end UnitDistance.BinaryTower
