module

public import UnitDistance.Ihara.Eight.Data

@[expose] public section

namespace UnitDistance.Ihara.Eight.Prices
set_option autoImplicit false

def A (x : ℚ) : ℚ := (1+x)^2*(1+x^2)^3

theorem A_pos {x : ℚ} (hx : 0 < x) : 0 < A x := by
  unfold A
  positivity

end UnitDistance.Ihara.Eight.Prices
