module

public import UnitDistance.Ihara.Ranks.Periodic

@[expose] public section

/-! Changing the precision of the local algebra does not change the image
of its derivative space in a nilpotent target. The extra Taylor letters
are absorbed by a cyclic shift and the truncation contributes zero. -/

namespace UnitDistance.Ihara.Ranks
open Module Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open UnitDistance.BinaryTower Presentation
open Presentation.Cycling (equation constraints idx orbit clock orb_weight)
open Slope
open Slope.Weights (shiftLetters)
variable {B : Type} [Ring B] [Algebra (ZMod 2) B] {K : Type} [Field K] [Algebra K B]
variable {F : ℕ → Submodule K B}
variable {d L r j m : ℕ} {C : Cut} {x : Fin (d+2) → B}


variable {N : ℕ}

theorem adapt_free (d H : ℕ) (hL : N ≤ L) (hm : 0 < m) (s j : ℕ) :
    equation d X H L s j m - equation d X H N (L-N+s) j m ∈ level X (N+1) := by
  let E := {p : Free (Fin (d+2)) | p ∈ level X (N+1)}
  let z := gen E
  let : CharP (AlgebraOf E) 2 := Presentation.char E (fun _ h => down X (Nat.succ_pos N) h)
  have hn : (level z (N+1)).toAddSubgroup = ⊥ := by
    rw [show level z (N+1) = ⊥ from truncated E (n:=N+1) (fun _ h => h)]; rfl
  have hg := ((orb_weight z H).shifted s).adapt hn hL j hm
  rw [qc_value _ (by positivity),show shiftLetters (shiftLetters (orbit H z) s) (L-N) =
    shiftLetters (orbit H z) (L-N+s) by funext q; simp [shiftLetters,add_assoc]] at hg
  apply ideal_bound E (n:=N+1) (fun _ h => h)
  apply (relation E).mp
  have hh (t i a b : ℕ) :
      project E (equation d X H t i a b) = equation d z H t i a b :=
    Cycling.map_eq d (project E).toRingHom X _ _ _
  rw [hh,hh]
  exact hg

theorem Filtered.eval_eq {ι : Type} (hf : Filtered F) (hn : F N = ⊥) {z : ι → B}
    (hz : ∀ i, z i ∈ F 1) {a b : Free ι} (h : a-b ∈ level X N) :
    eval z a = eval z b := by
  have hh := hf.eval_mem hz h
  rwa [hn,Submodule.mem_bot,map_sub,sub_eq_zero] at hh

theorem clock_period (hf : Filtered F) (hn : F N = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hr : N < 2^r) : clock x ^ (2^r) = 1 := by
  let E := {p : Free (Fin (d+2)) | p ∈ level X (N+1)}
  let : CharP (AlgebraOf E) 2 := Presentation.char E (fun _ h => down X (Nat.succ_pos N) h)
  have he := Cycling.killed (gen E) (truncated E (n:=N+1) (fun _ h => h)) hr
  have hm : clock (X : Fin (d+2) → Free _) ^ (2^r) - 1 ∈ level X (N+1) := by
    apply ideal_bound E (n:=N+1) (fun _ h => h)
    apply (relation E).mp
    rw [map_pow,map_one,clock,map_add,map_one]
    exact he
  have h := hf.eval_eq hn hx (down X (Nat.le_succ N) hm)
  simpa [clock] using h

theorem row_shift_eq (hf : Filtered F) (hn : F N = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hr : N < 2^r) (h0 : ∀ p ∈ constraints d C N (2^r), eval x p = 0)
    (ha : label C N j m) (s a : ℕ) :
    row K (translate d N r x (s+a*(d+1)) j m) =
      row K (translate d N r x s j m) := by
  have hu := clock_period hf hn hx hr
  refine le_antisymm (row_factor (translate_shift hf hn hx hr h0 ha s a))
    (row_factor (a:=clock x ^ a) ?_)
  intro i
  rw [translate_shift hf hn hx hr h0 ha,← mul_assoc,← pow_mul,← pow_add]
  have h : a + (2^r-1)*a = 2^r*a := by
    have h₁ : (2^r-1 : ℕ).succ = 2^r := by omega
    rw [Nat.add_comm,← Nat.succ_mul,h₁]
  rw [h,pow_mul,hu,one_pow,one_mul]

theorem label_mono (hL : N ≤ L) (ha : label C N j m) : label C L j m := by
  rcases ha with h | ⟨hj,hm,h₁,h₂,hw⟩
  · exact .inl h
  exact .inr ⟨hj,hm,h₁,h₂,hw.trans hL⟩

theorem label_pos (ha : label C L j m) : 0 < m := by
  rcases ha with ⟨_,rfl⟩ | ⟨_,hm,_⟩ <;> omega

theorem translate_adapt (hf : Filtered F) (hn : F N = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hL : N ≤ L) (ha : label C L j m) (s r : ℕ) :
    translate d L r x s j m = translate d N r x (L-N+s) j m :=
  hf.D_eq hn hx (adapt_free d _ hL (label_pos ha) s j)

theorem deep_label (ha : label C L j m) (hb : ¬ label C N j m) :
    N+1 ≤ weight j m := by
  rcases ha with h | ⟨hj,hm,h₁,h₂,_⟩
  · exact False.elim (hb (.inl h))
  rw [weight,ite_eq_right hj.ne']
  exact Nat.lt_of_not_ge (fun hw => hb (.inr ⟨hj,hm,h₁,h₂,hw⟩))

theorem raw_precision (hf : Filtered F) (hn : F N = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hL : N ≤ L) (hr : N < 2^r)
    (h0 : ∀ p ∈ constraints d C N (2^r), eval x p = 0) :
    raw K x (constraints d C L (2^r)) = raw K x (constraints d C N (2^r)) := by
  apply le_antisymm
  · refine iSup_le fun p => iSup_le fun hp => ?_
    rcases hp with h | ⟨s,j,m,ha,rfl⟩
    · rw [hf.D_zero hn hx (down X (Nat.succ_le_succ hL) h)]
      exact bot_le
    by_cases hb : label C N j m
    · change row K (translate d L r x s j m) ≤ _
      rw [translate_adapt hf hn hx hL ha]
      exact le_iSup_of_le (equation d X (2^r) N (L-N+s) j m)
        (le_iSup_of_le (show _ ∈ constraints d C N (2^r) from
          .inr ⟨L-N+s,j,m,hb,rfl⟩) le_rfl)
    rw [hf.D_zero hn hx (down X (deep_label ha hb) (equation_mem d r s ha))]
    exact bot_le
  · refine iSup_le fun p => iSup_le fun hp => ?_
    rcases hp with h | ⟨s,j,m,ha,rfl⟩
    · rw [hf.D_zero hn hx h]; exact bot_le
    let w := s + L*(d+1) - (L-N)
    have hw : L-N+w = s + L*(d+1) := by
      have hh : L ≤ L * (d+1) := Nat.le_mul_of_pos_right L (Nat.succ_pos d)
      unfold w
      omega
    have hb := label_mono hL ha
    have he := translate_adapt hf hn hx hL hb w r
    rw [hw] at he
    change row K (translate d N r x s j m) ≤ _
    rw [← row_shift_eq hf hn hx hr h0 ha s L,← he]
    exact le_iSup_of_le (equation d X (2^r) L w j m)
      (le_iSup_of_le (show _ ∈ constraints d C L (2^r) from
        .inr ⟨w,j,m,hb,rfl⟩) le_rfl)

end
end UnitDistance.Ihara.Ranks

