module

public import UnitDistance.Ihara.Eight.Prices.Basic

@[expose] public section

/-! Positivity of the rational factors, including arbitrarily long companions. -/

namespace UnitDistance.Ihara.Eight.Prices
open Finset
set_option autoImplicit false

theorem h_pos {x : ℚ} (hx : 0 < x) : 0 < h x := by
  unfold h
  positivity

theorem H_pos {x : ℚ} (hx : 0 < x) (v : ℕ) : 0 < H x v := by
  exact prod_pos fun i _ => add_pos zero_lt_one (pow_pos hx _)

theorem η_pos {x : ℚ} (hx : 0 < x) (q : ℕ) : 0 < η x q :=
  add_pos_of_pos_of_nonneg (div_pos zero_lt_one (h_pos hx))
    (sum_nonneg fun v _ => (div_pos (pow_pos hx _) (H_pos hx v)).le)

theorem u_pos_of_pos {x : ℚ} (hx : 0 < x) (hx' : x < 1) (k : ℕ) : 0 < u x k := by
  cases k with
  | zero =>
    exact mul_pos hx (add_pos (div_pos (sub_pos.mpr hx') (A_pos hx))
      (div_pos hx (h_pos hx)))
  | succ k =>
    rw [u_succ]
    exact add_pos (add_pos_of_pos_of_nonneg (div_pos zero_lt_one (h_pos hx))
      (sum_nonneg fun v _ => (div_pos (pow_pos hx _) (H_pos hx v)).le))
      (div_pos (pow_pos hx _) (H_pos hx k))

theorem u_pos (k : ℕ) : 0 < u t k := u_pos_of_pos t_pos t_lt k

theorem cstar_pos : 0 < cstar t := by decide +kernel

theorem cstar_lt : cstar t < 1 := by decide +kernel

theorem V_pos (g : ℕ) : 0 < V t g :=
  add_pos_of_pos_of_nonneg cstar_pos
    (sum_nonneg fun a _ => (mul_pos (pow_pos t_pos _) (u_pos (g-1-a))).le)

theorem initialPrice_pos : 0 < initialPrice t :=
  sum_pos (fun j _ => mul_pos (pow_pos t_pos _) (u_pos (9-j)))
    ⟨0, mem_range.mpr (by decide)⟩

theorem periodPrice_pos : 0 < periodPrice t :=
  add_pos (add_pos (mul_pos (pow_pos t_pos _) (V_pos _))
    (mul_pos (pow_pos t_pos _) (V_pos _))) (mul_pos (pow_pos t_pos _) (V_pos _))

theorem denominator_pos : 0 < 1-t^10 := by decide +kernel

theorem R_pos : 0 < R :=
  add_pos initialPrice_pos (div_pos periodPrice_pos denominator_pos)

end UnitDistance.Ihara.Eight.Prices
