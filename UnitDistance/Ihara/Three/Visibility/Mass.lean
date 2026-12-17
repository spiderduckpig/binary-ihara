module

public import Ihara.Weights

@[expose] public section

/-!
# A finite window of delayed coefficients

A layer of dimension x at degree d first contributes at cutoff d.
For the next Q cutoffs the hidden dimensions are u 0 through u (Q-1).
Beyond this window the estimate allows the full layer to be visible.
-/

namespace UnitDistance.Ihara.Three.Visibility
open _root_.Ihara Finset
noncomputable section
set_option autoImplicit false

def charge (d Q : ℕ) (x : ℚ) (u : ℕ → ℚ) (n : ℕ) : ℚ :=
  if d ≤ n then
    if n < d+Q then x - u (n-d) else x
  else 0

private theorem constant_mass (t x : ℚ) (Q : ℕ) :
    (1-t) * (∑ q ∈ range Q, t^q * x) + t^Q * x = x := by
  induction Q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, pow_succ]
    convert ih using 1
    ring

theorem mass_charge (t : ℚ) (d Q : ℕ) (x : ℚ) (u : ℕ → ℚ)
    {N : ℕ} (hN : d+Q ≤ N) :
    mass t N (charge d Q x u) =
      t^d * (x - (1-t) * ∑ q ∈ range Q, t^q * u q) := by
  have hs : Stable (charge d Q x u) (d+Q) := by
    intro n hn
    simp only [charge, ite_eq_left (show d ≤ n by omega), ite_eq_left (show d ≤ n+1 by omega),
      ite_eq_right (show ¬ n < d+Q by omega), ite_eq_right (show ¬ n+1 < d+Q by omega)]
  have he : (∑ n ∈ range (d+Q), t^n * charge d Q x u n) =
      t^d * ∑ q ∈ range Q, t^q * (x - u q) := by
    rw [sum_range_add, sum_eq_zero (s := range d), zero_add, mul_sum]
    · refine sum_congr rfl fun q hq => ?_
      have h := mem_range.mp hq
      rw [charge, ite_eq_left (show d ≤ d+q by omega), ite_eq_left (show d+q < d+Q by omega),
        Nat.add_sub_cancel_left, pow_add, mul_assoc]
    · intro n hn
      rw [charge, ite_eq_right (not_le.mpr (mem_range.mp hn)), mul_zero]
  rw [mass_end t hs _ hN, mass, he, charge, ite_eq_left (show d ≤ d+Q by omega),
    ite_eq_right (lt_irrefl _), pow_add]
  simp only [mul_sub, sum_sub_distrib]
  calc
    _ = t^d * (((1-t) * (∑ q ∈ range Q, t^q * x) + t^Q * x) -
        (1-t) * ∑ q ∈ range Q, t^q * u q) := by ring
    _ = _ := by rw [constant_mass, mul_sub]

end
end UnitDistance.Ihara.Three.Visibility
