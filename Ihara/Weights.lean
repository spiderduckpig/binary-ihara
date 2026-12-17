module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite geometric average with the terminal weight retained

A constant tail can be replaced exactly by its value at the cutoff.
All estimates in this file take place over the rationals.
-/

namespace Ihara

open Finset
set_option autoImplicit false

def mass (t : ℚ) (N : ℕ) (a : ℕ → ℚ) : ℚ :=
  (1-t) * (∑ n ∈ range N, t^n * a n) + t^N * a N

theorem mass_step (t : ℚ) (N : ℕ) (a : ℕ → ℚ) :
    mass t (N+1) a = mass t N a + t^(N+1) * (a (N+1) - a N) := by
  simp only [mass, sum_range_succ, pow_succ]
  ring

theorem mass_mono {t : ℚ} (ht : 0 < t) (ht' : t < 1) (N : ℕ) {a b : ℕ → ℚ}
    (h : ∀ n, a n ≤ b n) : mass t N a ≤ mass t N b := by
  exact add_le_add
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h i) (pow_nonneg ht.le _)) (sub_nonneg.mpr ht'.le))
    (mul_le_mul_of_nonneg_left (h N) (pow_nonneg ht.le _))

theorem mass_add (t : ℚ) (N : ℕ) (a b : ℕ → ℚ) :
    mass t N (fun n => a n + b n) = mass t N a + mass t N b := by
  simp only [mass, mul_add, sum_add_distrib]
  ring

theorem mass_scale (t : ℚ) (N : ℕ) (c : ℚ) (a : ℕ → ℚ) :
    mass t N (fun n => c * a n) = c * mass t N a := by
  have he : (∑ n ∈ range N, t^n * (c * a n)) = c * (∑ n ∈ range N, t^n * a n) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  unfold mass
  rw [he]
  ring

theorem mass_sum {ι : Type*} (t : ℚ) (N : ℕ) (s : Finset ι) (a : ι → ℕ → ℚ) :
    mass t N (fun n => ∑ i ∈ s, a i n) = ∑ i ∈ s, mass t N (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [mass_add, ih]

def Stable (a : ℕ → ℚ) (m : ℕ) : Prop := ∀ n, m ≤ n → a (n+1) = a n

theorem mass_end (t : ℚ) {a : ℕ → ℚ} {m : ℕ} (ha : Stable a m)
    (N : ℕ) (hm : m ≤ N) : mass t N a = mass t m a := by
  induction N, hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [mass_step, ha n hn, sub_self, mul_zero, add_zero, ih]

theorem mass_late (t : ℚ) (m : ℕ) (a : ℕ → ℚ) (ha : a 0 = 0) :
    mass t (m+1) (fun n => a (n-1)) = t * mass t m a := by
  unfold mass
  rw [sum_range_succ', pow_succ]
  simp only [Nat.add_sub_cancel, Nat.zero_sub, ha, mul_zero, add_zero]
  simp only [pow_succ', mul_assoc, ← mul_sum]
  ring

theorem mass_delay (t : ℚ) (m : ℕ) (a : ℕ → ℚ) (ha : a 0 = 0) (i : ℕ) :
    mass t (m+i) (fun n => a (n-i)) = t^i * mass t m a := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hv := mass_late t (m+i) (fun n => a (n-i)) (by simpa using ha)
    simp only [Nat.sub_sub, Nat.add_comm 1 i] at hv
    rw [← Nat.add_assoc, hv, ih, pow_succ', mul_assoc]

theorem mass_convolution (t : ℚ) (m : ℕ) (a : ℕ → ℚ) (ha : a 0 = 0)
    (hs : Stable a m) (c : ℕ → ℚ) :
    mass t (m+m) (fun n => ∑ i ∈ range m, c i * a (n-i)) =
      (∑ i ∈ range m, c i * t^i) * mass t m a := by
  rw [mass_sum t _ _ (fun i n => c i * a (n-i)), sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  have him := mem_range.mp hi
  have hd : Stable (fun n => a (n-i)) (m+i) := by
    intro n hn
    change a (n+1-i) = a (n-i)
    rw [show n+1-i = n-i+1 by omega]
    exact hs _ (by omega)
  rw [mass_scale, mass_end t hd _ (by omega), mass_delay t m a ha, mul_assoc]

end Ihara
