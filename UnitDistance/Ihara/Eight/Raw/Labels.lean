module

public import UnitDistance.Ihara.Three.Labels
public import UnitDistance.Ihara.Ranks.Top

@[expose] public section

/-! For a cut at least 191/64, a numerator below three has six
consecutive high bits in its fractional part and at least one more
lower bit. Its capped weight is already nine. -/

namespace UnitDistance.Ihara.Eight.Raw
open UnitDistance.BinaryTower (ones ones_block)
open UnitDistance.BinaryTower.Slope (ones_pos)
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {C : High.Cut} {N j m : ℕ}

private theorem high_weight (hl : 191*2^j < 64*m) (hu : m < 3*2^j) :
    9 ≤ High.weight j m := by
  have hj : 6 < j := by
    by_contra! h
    have hh : 2^j ≤ 64 := Nat.pow_le_pow_right (by decide) h
    omega
  obtain ⟨k,rfl⟩ : ∃ k, j = 6+k := ⟨j-6,by omega⟩
  have he : 2^(6+k) = 64*2^k := pow_add _ _ _
  rw [he] at hl hu
  let v := m-191*2^k
  have hv : v < 2^k := by unfold v; omega
  have hb : v+2^k*63 < 2^(6+k) := by omega
  have hm : m = v+2^k*63+2^(6+k)*2 := by unfold v; omega
  have hp := ones_pos (show 0 < v by unfold v; omega)
  rw [hm,High.Profile.weight_two hb,ones_block k _ _ hv,show ones 63=6 by decide +kernel]
  omega

theorem classify (hc : 191*C.b ≤ 64*C.a) (h : High.label C N j m) :
    m = Three.num j ∨ 9 ≤ High.weight j m := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hj,ho,hl,hu,_⟩
  · exact Or.inl rfl
  by_cases hm : m < 3*2^j
  · right
    refine high_weight ?_ hm
    apply Nat.lt_of_mul_lt_mul_left (a:=C.b)
    calc
      C.b * (191 * 2^j) = 191 * C.b * 2^j := by ring
      _ ≤ 64 * C.a * 2^j := Nat.mul_le_mul_right _ hc
      _ = 64 * (C.a * 2^j) := by ring
      _ < 64 * (C.b * m) := Nat.mul_lt_mul_of_pos_left hl (by decide)
      _ = C.b * (64 * m) := by ring
  left
  have ht : m < 3 * 2^j + 3 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=C.b)
    have h' := Nat.mul_lt_mul_of_pos_right C.hi (Nat.succ_pos (2^j))
    exact (hu.trans_lt h').trans_eq (by rw [Nat.succ_eq_add_one]; ring)
  have he : 2^j%2 = 0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [pow_succ]
    omega
  unfold Three.num
  omega

end UnitDistance.Ihara.Eight.Raw
