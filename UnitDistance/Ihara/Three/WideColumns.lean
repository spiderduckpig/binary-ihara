module

public import UnitDistance.Ihara.Three.Columns
public import UnitDistance.Ihara.Three.OperatorsEval
public import UnitDistance.Ihara.Three.Extra
public import UnitDistance.Ihara.Wild.Forms

@[expose] public section

/-!
# Above-cut coefficients and their cyclic derivative rows

The pole estimate has a fixed additive allowance. An arbitrary coefficient
strictly above the cut can be shifted by whole periods to a scale where
the gap exceeds the allowance. Conjugating back gives vanishing even when
the equation is absent from the presentation. Its derivative can therefore
be reduced to one of the residue shifts.
-/

namespace UnitDistance.Ihara.Three
open UnitDistance.BinaryTower.Presentation (Free X level eval down)
open UnitDistance.BinaryTower.Presentation.Cycling (clock idx equation orb_weight)
open UnitDistance.BinaryTower.Slope (qc_value)
open Ranks (Filtered row raw turn_free adapt_free clock_period)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {B K : Type} [Field K] [Ring B] [Algebra K B] [Algebra (ZMod 2) B]
    {F : ℕ → Submodule K B} {C : High.Cut} {d L r j m : ℕ}

namespace Operators
variable {x : Fin (d+2) → B}

theorem revOrbit_sub (hf : Filtered F) (hx : ∀ i, x i ∈ F 1) (r i : ℕ) :
    revOrbit r x i - x (idx d i) ∈ F 2 := by
  have h := rev_level (Wild.orbit_first (X (I:=Fin (d+2))) (2^r) i)
  rw [rev_sub,rev_X,← revOrbit_X] at h
  have hh := hf.eval_mem hx h
  rwa [map_sub,eval_revOrbit,UnitDistance.BinaryTower.Presentation.eval_X] at hh

/-- Identify the operator coefficient on the dyadic grid with an unshifted
equation, before evaluation or truncation. -/
theorem q_scale (d r k j m : ℕ) :
    q (revOrbit r (X : Fin (d+2) → _)) (2^(k+j)) (m * 2^k) =
      rev (equation d X (2^r) k 0 j m) := by
  let _ : CharP (Free (Fin (d+2))) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (Free (Fin (d+2)))).injective 2
  rw [q_revOrbit_X,Nat.mul_comm m,qc_value _ (by positivity)]
  rfl

private theorem scale_diff (d r L j : ℕ) (hm : 0 < m) (s : ℕ) :
    q (revOrbit r (X : Fin (d+2) → _)) (2^(L+s+j)) (m * 2^(L+s)) -
      rev (equation d X (2^r) L s j m) ∈ level X (L+1) := by
  have h := rev_level (adapt_free d (2^r) (Nat.le_add_right L s) hm 0 j)
  rw [rev_sub,Nat.add_sub_cancel_left] at h
  rw [q_scale]
  exact h

theorem Δ_adapt (hf : Filtered F) (hl : F L = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hm : 0 < m) (s : ℕ) :
    Δ r x (2^(L+s+j)) (m * 2^(L+s)) = translate d L r x s j m :=
  hf.D_eq hl hx (scale_diff d r L j hm s)

theorem q_adapt (hf : Filtered F) (hl : F L = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hm : 0 < m) (s : ℕ) :
    q (revOrbit r x) (2^(L+s+j)) (m * 2^(L+s)) =
      eval x (rev (equation d X (2^r) L s j m)) := by
  rcases subsingleton_or_nontrivial B with h|h
  · exact Subsingleton.elim _ _
  let _ : CharP B 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) B).injective 2
  rw [← eval_q]
  exact hf.eval_eq hl hx (down X (Nat.le_succ L) (scale_diff d r L j hm s))

private theorem cancel_turn (hf : Filtered F) (hl : F L = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hr : L < 2^r) (s j m : ℕ)
    (h : eval x (rev (equation d X (2^r) L (s+(d+1)) j m)) = 0) :
    eval x (rev (equation d X (2^r) L s j m)) = 0 := by
  have ht := rev_level (turn_free d hr s j m)
  rw [rev_sub] at ht
  have he := hf.eval_eq hl hx (down X (Nat.le_succ L) ht)
  have hc : rev (clock (X : Fin (d+2) → Free _)) = clock X := by simp [clock]
  have hc' : eval x (clock X) = clock x := by simp [clock]
  rw [h,rev_mul,rev_mul,rev_pow,hc,map_mul,map_mul,map_pow,hc'] at he
  have hu : clock x ^ (2^r-1) * clock x = 1 := by
    rw [← pow_succ,show 2^r-1+1 = 2^r by omega,clock_period hf hl hx hr]
  let y := eval x (rev (equation d X (2^r) L s j m))
  calc
    y = (clock x ^ (2^r-1) * clock x) * y * (clock x ^ (2^r-1) * clock x) := by
      rw [hu,one_mul,mul_one]
    _ = clock x ^ (2^r-1) * (clock x * (y * clock x ^ (2^r-1))) * clock x := by
      simp only [mul_assoc]
    _ = 0 := by rw [← he,mul_zero,zero_mul]

private theorem large_gap {k : ℕ} (hm : C.a*2^j < C.b*m)
    (hk : High.slack C (L+2) L L < 2^k) :
    C.a * 2^(k+j) + High.slack C (L+2) L L < C.b * (m * 2^k) := by
  have h := Nat.mul_le_mul_right (2^k) (show C.a*2^j+1 ≤ C.b*m from hm)
  rw [Nat.add_mul,Nat.one_mul] at h
  rw [Nat.add_comm k j,pow_add,← Nat.mul_assoc,← Nat.mul_assoc C.b]
  exact (Nat.add_lt_add_left hk _).trans_le h

private theorem above_pos (hm : C.a*2^j < C.b*m) : 0 < m := by
  by_contra! h
  rw [show m = 0 by omega,Nat.mul_zero] at hm
  omega

/-- Above the strict cut, every translate is a solution, regardless of
whether the corresponding pair was retained as a defining relation. -/
theorem eval_above (hf : Filtered F) (hl : F L = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hr : L < 2^r) (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0)
    (hm : C.a*2^j < C.b*m) (s : ℕ) :
    eval x (rev (equation d X (2^r) L s j m)) = 0 := by
  rcases subsingleton_or_nontrivial B with h|h
  · exact Subsingleton.elim _ _
  let _ : CharP B 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) B).injective 2
  have back (a : ℕ) :
      eval x (rev (equation d X (2^r) L (s+a*(d+1)) j m)) = 0 →
      eval x (rev (equation d X (2^r) L s j m)) = 0 := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact fun h => ih (cancel_turn hf hl hx hr _ _ _ h)
  let D := High.slack C (L+2) L L
  apply back D
  rw [← q_adapt hf hl hx (above_pos hm)]
  apply q_pole h0 (large_gap hm _)
  have hd : D ≤ D*(d+1) := Nat.le_mul_of_pos_right D (Nat.succ_pos _)
  exact (show D ≤ L+(s+D*(d+1)) by omega).trans_lt Nat.lt_two_pow_self

theorem q_above (hf : Filtered F) (hl : F L = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hr : L < 2^r) (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0)
    (hm : C.a*2^j < C.b*m) (s : ℕ) :
    q (revOrbit r x) (2^(L+s+j)) (m * 2^(L+s)) = 0 := by
  rw [q_adapt hf hl hx (above_pos hm),eval_above hf hl hx hr h0 hm]

theorem translate_above_turn (hf : Filtered F) (hl : F L = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hr : L < 2^r) (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0)
    (hm : C.a*2^j < C.b*m) (s : ℕ) (i : Fin (d+2)) :
    translate d L r x (s+(d+1)) j m i = clock x * translate d L r x s j m i := by
  have ht := rev_level (turn_free d hr s j m)
  rw [rev_sub] at ht
  have hp : equation d X (2^r) L s j m ∈ level X 1 :=
    ((orb_weight X (2^r)).shifted s).aug _ _
  rw [translate,translate,hf.D_eq hl hx ht,D_rev_clock hp (eval_above hf hl hx hr h0 hm s)]

theorem translate_above_shift (hf : Filtered F) (hl : F L = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hr : L < 2^r) (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0)
    (hm : C.a*2^j < C.b*m) (s a : ℕ) :
    translate d L r x (s+a*(d+1)) j m = clock x ^ a • translate d L r x s j m := by
  funext i
  change _ = clock x ^ a * translate d L r x s j m i
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,translate_above_turn hf hl hx hr h0 hm,ih,
      pow_succ',mul_assoc]

theorem Δ_translate (hf : Filtered F) (hl : F L = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hr : L < 2^r) (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0)
    (hm : C.a*2^j < C.b*m) (s : ℕ) :
    Δ r x (2^(L+s+j)) (m * 2^(L+s)) =
      clock x ^ (s/(d+1)) • translate d L r x (s%(d+1)) j m := by
  rw [Δ_adapt hf hl hx (above_pos hm),← translate_above_shift hf hl hx hr h0 hm,
    Nat.mul_comm (s/(d+1)),Nat.mod_add_div]

/-- Shifting by a multiple of the clock order recovers the row itself
at an arbitrarily large scale. No stability of a containing space is needed. -/
theorem Δ_large (hf : Filtered F) (hl : F L = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hr : L < 2^r) (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0)
    (hm : C.a*2^j < C.b*m) (s H : ℕ) :
    ∃ k, H < 2^k ∧ Δ r x (2^(k+j)) (m * 2^k) = translate d L r x s j m := by
  refine ⟨L+(s+(2^r*H)*(d+1)),?_,?_⟩
  · have ha : H ≤ 2^r*H := Nat.le_mul_of_pos_left H (by positivity)
    have hb : 2^r*H ≤ (2^r*H)*(d+1) := Nat.le_mul_of_pos_right (2^r*H) (Nat.succ_pos d)
    exact (show H ≤ L+(s+(2^r*H)*(d+1)) by omega).trans_lt Nat.lt_two_pow_self
  rw [Δ_adapt hf hl hx (above_pos hm),translate_above_shift hf hl hx hr h0 hm,
    pow_mul,clock_period hf hl hx hr,one_pow,one_smul]

end Operators

/-- Above or on the slope-three boundary, the cut 2456/819 retains
only the standard numerators, and their indices are automatically bounded. -/
theorem cut_label_cases (hL : 12 ≤ L) (ha : High.label cut L j m) :
    (j < L+2 ∧ m = num j) ∨ extraLabel L j m := by
  by_cases hm : m < 3*2^j
  · exact .inr ⟨ha,hm⟩
  left
  rcases ha with ⟨rfl,rfl⟩ | ⟨hj,ho,_,hu,_⟩
  · exact ⟨by omega,rfl⟩
  have he : 2^j%2 = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [pow_succ]
    omega
  change 819*m ≤ 2456*(2^j+1) at hu
  have hb : j < 11 := by
    by_contra! hn
    have ht : 2048 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    omega
  unfold num
  omega

/-- At the ladder cut it suffices to span the standard columns and
the extra columns below slope three, all at the same precision. -/
theorem wide_raw {x : Fin 8 → B}
    (hf : Filtered F) (hl : F L = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hL : 12 ≤ L) (hr : L < 2^r)
    (h0 : ∀ p ∈ constraints 6 cut L (2^r), eval x p = 0) :
    raw K x (constraints 6 cut L (2^r)) ≤
      (⨆ c : Slot 6 L, row K (column 6 L r x c)) ⊔
      (⨆ c : LowerSlot L, row K (lowerColumn L r x c)) := by
  refine iSup_le fun p => iSup_le fun hp => ?_
  obtain ⟨q,hq,rfl⟩ := hp
  rcases hq with h | ⟨s,j,m,ha,rfl⟩
  · rw [hf.D_zero hl hx (rev_level h)]
    exact bot_le
  change row K (translate 6 L r x s j m) ≤ _
  have he := row_shift_eq hf hl hx hr h0 ha (s%7) (s/7)
  rw [show 6+1 = 7 by rfl,Nat.mul_comm (s/7),Nat.mod_add_div] at he
  rw [he]
  let i : Fin 7 := ⟨s%7,Nat.mod_lt _ (by decide)⟩
  rcases cut_label_cases hL ha with ⟨hj,rfl⟩ | h
  · exact le_sup_of_le_left (le_iSup_of_le ((i,⟨j,hj⟩) : Slot 6 L) le_rfl)
  exact le_sup_of_le_right (le_iSup_of_le ((i,⟨(j,m),h⟩) : LowerSlot L) le_rfl)

end
end UnitDistance.Ihara.Three
