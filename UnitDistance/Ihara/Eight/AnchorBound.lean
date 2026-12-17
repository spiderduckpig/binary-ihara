module

public import UnitDistance.Ihara.Eight.AnchorScaled
public import UnitDistance.Ihara.Eight.Cube
public import UnitDistance.Ihara.Eight.Earlier.Basic
public import UnitDistance.Ihara.Eight.Increment
public import UnitDistance.Ihara.Eight.Prices.Delay
public import UnitDistance.Ihara.Eight.Sums.Basic

@[expose] public section

/-! # Price of a single anchor

The folded cube belongs to the first delay. Since the delay is a graded
left ideal, every multiple of the cube contributes to the same discount.
The two required PBW slots account for a fraction t³ / ((1+t)(1+t²)).
-/

namespace UnitDistance.Ihara.Eight
open Three (Flag RowStable ideal right_le seq sz sz_mono)
open Three.Operators (revOrbit)
open Ranks (Filtered hilbert)
open Prices (t t_pos t_lt)
set_option autoImplicit false

variable {K B : Type} [Field K] [Ring B] [Algebra K B] [FiniteDimensional K B]
    {F : Flag K B} {L i j k m S : ℕ}

/-- Any delayed cubic with the indicated density earns the anchor discount. -/
theorem inc_of_cube {ι : Type} {R : Submodule K (ι → B)} [FiniteDimensional K R]
    {b : ι → B} {d : ℕ} {z : B} {x : ℚ}
    (hf : Filtered F) (hl : F L = ⊥) (ht : 0 < x) (ht' : x < 1)
    (hr : RowStable R) (hd : 0 < d) (hb : b ∈ R ⊔ Ranks.W F (d-1))
    (hz : Admits F R b d 1 3 z)
    (hsize : x^3 / Prices.h x * hilbert F x L ≤ sz F x L (ideal F 3 z)) :
    inc F R b x L ≤ x^d * Prices.cstar x * hilbert F x L := by
  have hle : ideal F 3 z ≤ Delay F R b d 1 :=
    right_le (delay_valid hf) (fun _ _ hv => delay_left_all hf hr hv (mem_delay.mpr hz))
  refine (inc_le hf hl ht ht' hr hd hb 1).trans
    (Prices.anchor_sum_le (A := fun q => sz F x L (Delay F R b d q)) ht ht' ?_)
  exact hsize.trans (sz_mono F L ht.le hle)

variable [Algebra (ZMod 2) B] [CharP B 2] {x : Fin 8 → B} {r : ℕ}

theorem anchor_bound_of_slack (hf : Filtered F) (hl : F L = ⊥) (hx : ∀ u, x u ∈ F 1)
    (h : Laws F (revOrbit r x) (wideD (revOrbit r x)) S)
    (had : ∀ n, ∃ T : Delays.Frame F, Adapted T (seq x n 0) (seq x n 1)
      (seq x n 6) (seq x n 5) (seq x n 4))
    (hi : i = j+k) (hs : S < 2^k) (hlabel : High.label cut L j m)
    (ha : Code.anchor (typeIndex j m) = true) :
    inc F (earlier K (wideD (revOrbit r x)) S i (m*2^k))
      (wideD (revOrbit r x) i (m*2^k)) t L ≤ rowPrice j m * hilbert F t L := by
  obtain ⟨hd, hb, hz⟩ := anchor_scaled hf hx h hlabel ha hi hs rfl
  let _ := earlier_finite h hf hl i (m*2^k)
  rw [rowPrice_anchor ha]
  exact inc_of_cube hf hl t_pos t_lt (earlier_stable K _ _ _ _) hd
    (Submodule.mem_sup_right hb) hz (cube_bound hf hl t_pos had k)

/-- The anchor branch of the single-top price estimate. -/
theorem anchor_bound (hf : Filtered F) (hl : F L = ⊥) (hx : ∀ u, x u ∈ F 1)
    (h : Laws F (revOrbit r x) (wideD (revOrbit r x)) S)
    (had : ∀ n, ∃ T : Delays.Frame F, Adapted T (seq x n 0) (seq x n 1)
      (seq x n 6) (seq x n 5) (seq x n 4))
    (hi : i = j+k) (hk : 10 ≤ k) (hs : 2*S < 2^(k-10)) (hlabel : High.label cut L j m)
    (ha : Code.anchor (typeIndex j m) = true) :
    inc F (earlier K (wideD (revOrbit r x)) S i (m*2^k))
      (wideD (revOrbit r x) i (m*2^k)) t L ≤ rowPrice j m * hilbert F t L := by
  have hp : 2^(k-10) ≤ 2^k := Nat.pow_le_pow_right (by decide)
    ((Nat.le_add_right _ 10).trans (Nat.sub_add_cancel hk).le)
  exact anchor_bound_of_slack hf hl hx h had hi (by omega) hlabel ha

end UnitDistance.Ihara.Eight
