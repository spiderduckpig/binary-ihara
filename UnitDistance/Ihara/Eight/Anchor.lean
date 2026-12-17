module

public import UnitDistance.Ihara.Eight.AnchorBracket
public import UnitDistance.Ihara.Eight.Quartic
public import UnitDistance.Ihara.Eight.Wide
public import UnitDistance.Ihara.Three.Back

@[expose] public section

/-! # The one-step discount for an anchor

Apply the commutator identity before evaluation, with the lowest letter
on the outside of the anchor. The other derivative is the quartic row
at the lower top, which belongs to the span of the earlier rows.
-/

namespace UnitDistance.Ihara.Eight
open Three Three.Operators
open UnitDistance.BinaryTower.Presentation (Free X level eval letter down all_words mul eval_X)
open UnitDistance.BinaryTower.Slope (bit bit_mul)
set_option autoImplicit false
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B] [Algebra (ZMod 2) B]
    [CharP B 2] {F : Flag K B} {S i k w m r b t : ℕ} {y : ℕ → B}

private theorem anchor_vanish (h : Laws F y (wideD y) S) (hc : aboveCut S i w) :
    eval y (q X (2^i) w) = 0 := by
  rw [wide_eval, ← entry_zero]
  exact h.pole i 0 w hc

/-- The earlier quartic derivative absorbs the cubic multiplier. -/
theorem anchor_multiplier (hf : Ranks.Filtered F) (h : Laws F y (wideD y) S)
    (hki : k < i) (hk : aboveCut S k (4*2^k)) (hd : 2^k ∣ w) (hb : bit (2^k) w)
    (hlo : 2*2^i ≤ w) (hhi : w < 3*2^i) (hc : aboveCut S i w) :
    y k ^ 3 • wideD y i w ∈ earlier K (wideD y) S i w ⊔ Ranks.W F (High.weight i w+3) := by
  let _ : CharP (Free ℕ) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (Free ℕ)).injective 2
  have hg : Ranks.Filtered (level (X : ℕ → Free ℕ)) :=
    ⟨down X, all_words _, fun hu hv => mul hu hv⟩
  have hu := above_double hki hlo hd hb
  have hv := q_weight hg (letter X) (i := i) le_rfl (w-2^k)
  have hQ := q_outer hg (letter X) hki hlo hhi hd hb
  rw [← drop_coin hki hd hb] at hQ
  have hP := q_quartic hg (letter X) k
  have he := anchor_derivative hf h.letter (letter X k) hv
    (q_bound hg (letter X) (i := i) le_rfl (show 1*2^i ≤ w-2^k by omega))
    hQ hP (q_bound hg (letter X) (i := i) le_rfl (show 1*2^i ≤ w by omega))
    (q_bound hg (letter X) (i := k) le_rfl (show 1*2^k ≤ 4*2^k by omega))
    (anchor_vanish h hc) (anchor_vanish h hk)
  rw [eval_X, show High.weight i (w-2^k)+4 = High.weight i w+3 by
    rw [← drop_coin hki hd hb]] at he
  let R := earlier K (wideD y) S i w
  let v := eval y (q X (2^i) (w-2^k))
  have hr : Ranks.row K (wideD y k (4*2^k)) ≤ R :=
    le_iSup_of_le k (le_iSup_of_le (4*2^k) (le_iSup_of_le (Or.inl hki) (le_iSup_of_le hk le_rfl)))
  have hvR : v • wideD y k (4*2^k) ∈ R := hr ⟨v, rfl⟩
  change y k ^ 3 • wideD y i w + v • wideD y k (4*2^k) ∈ Ranks.W F (High.weight i w+3) at he
  have hsub := (R ⊔ Ranks.W F (High.weight i w+3)).sub_mem
    (Submodule.mem_sup_right he) (Submodule.mem_sup_left hvR)
  rwa [add_sub_cancel_right] at hsub

theorem anchor (hf : Ranks.Filtered F) (h : Laws F y (wideD y) S)
    (hki : k < i) (hs : S < 2^k) (hw : w = m*2^k) (hm : m%2 = 1)
    (hlo : 2*2^i < w) (hhi : w < 3*2^i) (hc : aboveCut S i w) :
    wideD y i w ∈ Ranks.W F (High.weight i w - 1) ∧
    Admits F (earlier K (wideD y) S i w) (wideD y i w) (High.weight i w) 1 3 (y k ^ 3) := by
  have hk : aboveCut S k (4*2^k) := by
    have hcut : cut.a+1 ≤ cut.b*4 := by
      have := cut.hi
      omega
    have hh := Nat.mul_le_mul_right (2^k) hcut
    rw [Nat.succ_mul, Nat.mul_assoc] at hh
    exact (Nat.add_lt_add_left hs _).trans_le hh
  have hd : 2^k ∣ w := ⟨m, hw.trans (Nat.mul_comm _ _)⟩
  have hb : bit (2^k) w := by rw [hw, Nat.mul_comm m, bit_mul]; exact hm
  refine ⟨h.weight i w, ?_, y k ^ 3, by rw [sub_self]; exact Submodule.zero_mem _, ?_⟩
  · rw [pow_succ, pow_two]
    exact hf.mul (hf.mul (h.letter k) (h.letter k)) (h.letter k)
  · exact anchor_multiplier hf h hki hk hd hb hlo.le hhi hc

/-- Replace the cubic multiplier by the folded letter's cube in the
associated graded, keeping the same lift in the original algebra. -/
theorem anchor_fold {x : Fin 8 → B} (hf : Ranks.Filtered F) (hx : ∀ j, x j ∈ F 1)
    (h : Laws F (revOrbit r x) (wideD (revOrbit r x)) S)
    (hki : k < i) (hs : S < 2^k) (hw : w = m*2^k) (hm : m%2 = 1)
    (hlo : 2*2^i < w) (hhi : w < 3*2^i) (hc : aboveCut S i w) (hbk : k = b + 7*t) :
    Admits F (earlier K (wideD (revOrbit r x)) S i w) (wideD (revOrbit r x) i w)
      (High.weight i w) 1 3 (seq x b 0 ^ 3) := by
  have ha := back_letter hf hx r hbk (Nat.zero_le k)
  have hg : PairInitial.Agree F 3 (revOrbit r x k ^ 3) (seq x b 0 ^ 3) := by
    rw [pow_succ, pow_succ _ 2]
    exact (ha.sq hf).mul ha hf
  obtain ⟨_, u, hu, hv⟩ := (anchor hf h hki hs hw hm hlo hhi hc).2
  refine ⟨hg.right, u, ?_, hv⟩
  simpa only [sub_add_sub_cancel] using (F _).add_mem hu hg.diff

end
end UnitDistance.Ihara.Eight
