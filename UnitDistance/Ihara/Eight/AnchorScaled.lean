module

public import UnitDistance.Ihara.Eight.Anchor
public import UnitDistance.Ihara.Eight.Types

@[expose] public section

/-! # Anchor discount at every admissible scale

A strict integer distance above the cut becomes at least one full
power of two after scaling. This absorbs the pole allowance and permits
the cubic discount at exactly the classified degree.
-/

namespace UnitDistance.Ihara.Eight
open Three (Flag seq extra_weight_scale)
open Three.Operators (revOrbit)
set_option autoImplicit false

variable {i j k m w S L : ℕ}

theorem anchor_min_shift {u : Code} (ha : u.anchor = true) : 11 ≤ u.shift := by
  rcases u with z | ⟨n,b,a⟩
  · cases ha
  · have hb : 11 ≤ d b := by fin_cases b <;> decide
    rw [Code.shift]
    omega

theorem anchor_scaled_data (h : High.label cut L j m)
    (ha : Code.anchor (typeIndex j m) = true) (hi : i = j+k) (hs : S < 2^k)
    (hw : w = m*2^k) :
    k < i ∧ m%2 = 1 ∧ 2*2^i < w ∧ w < 3*2^i ∧ aboveCut S i w ∧
      High.weight i w = Code.shift (typeIndex j m) := by
  obtain ⟨hj, ho, hu, hd⟩ := typeIndex_anchor h ha
  have hc : cut.a*2^j < cut.b*m := by
    rcases h with ⟨hj', _⟩ | ⟨_, _, h', _⟩
    · omega
    exact h'
  have hl : 2*2^j < m := by
    have hlow := Nat.mul_lt_mul_of_pos_right cut.lo (by positivity : 0 < 2^j)
    rw [Nat.mul_comm 2, Nat.mul_assoc] at hlow
    exact Nat.lt_of_mul_lt_mul_left (hlow.trans hc)
  have hp : 0 < 2^k := by positivity
  subst i w
  refine ⟨by omega, ho, ?_, ?_, ?_, ?_⟩
  · rw [pow_add, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hl hp
  · rw [pow_add, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hu hp
  · have hm := Nat.mul_le_mul_right (2^k) (Nat.succ_le_of_lt hc)
    rw [Nat.succ_mul, Nat.mul_assoc, Nat.mul_assoc, ← pow_add] at hm
    exact (Nat.add_lt_add_left hs _).trans_le hm
  · rw [Nat.add_comm j k, extra_weight_scale, hd]

theorem anchor_scaled {K B : Type} [Field K] [Ring B] [Algebra K B] [Algebra (ZMod 2) B]
    [CharP B 2] {F : Flag K B} {x : Fin 8 → B} {r : ℕ}
    (hf : Ranks.Filtered F) (hx : ∀ j, x j ∈ F 1)
    (h : Laws F (revOrbit r x) (wideD (revOrbit r x)) S)
    (hlabel : High.label cut L j m) (ha : Code.anchor (typeIndex j m) = true)
    (hi : i = j+k) (hs : S < 2^k) (hw : w = m*2^k) :
    0 < Code.shift (typeIndex j m) ∧
    wideD (revOrbit r x) i w ∈ Ranks.W F (Code.shift (typeIndex j m)-1) ∧
    Admits F (earlier K (wideD (revOrbit r x)) S i w) (wideD (revOrbit r x) i w)
      (Code.shift (typeIndex j m)) 1 3 (seq x k 0 ^ 3) := by
  obtain ⟨hki, ho, hl, hu, hc, hd⟩ := anchor_scaled_data hlabel ha hi hs hw
  refine ⟨lt_of_lt_of_le (by decide : 0 < 11) (anchor_min_shift ha), ?_⟩
  rw [← hd]
  exact ⟨h.weight i w, anchor_fold hf hx h hki hs hw ho hl hu hc
    (show k = k+7*0 by simp)⟩

end UnitDistance.Ihara.Eight
