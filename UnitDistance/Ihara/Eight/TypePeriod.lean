module

public import UnitDistance.Ihara.Eight.Code
public import UnitDistance.Ihara.High.Period

@[expose] public section

/-!
# Thirteen-level reduction for the cut 24554/8191

Increasing the level by thirteen adds 24554 copies of the old
denominator. This preserves both endpoints of the label test relative
to the numerator. Once m is below three times the denominator, the
period inserts a block of ten ones into each capped weight.
-/

namespace UnitDistance.Ihara.Eight
open High.Profile (entry)
open BinaryTower (ones ones_block)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace TypePeriod

variable {j m : ℕ}

theorem entry_shift (hj : 0 < j) :
    entry cut (j+13) (m+2^j*24554) ↔ entry cut j m := by
  simp only [entry,cut,pow_add,show (2:ℕ)^13 = 8192 by decide]
  omega

theorem previous (hj : 0 < j) (h : entry cut (j+13) m) :
    ∃ v, m = v+2^j*24554 ∧ entry cut j v := by
  have he : m = (m-2^j*24554) + 2^j*24554 := by
    simp only [entry,cut,pow_add,show (2:ℕ)^13 = 8192 by decide] at h
    omega
  refine ⟨_,he,(entry_shift hj).mp ?_⟩
  rwa [← he]

theorem late (hj : 10 ≤ j) (h : entry cut j m) :
    2*2^j ≤ m-3 ∧ m < 3*2^j := by
  have h₁ : 1024 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have h₂ : 2^j % 2 = 0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [pow_succ]
    omega
  simp only [entry,cut] at h
  omega

theorem weight_shift (hl : 2*2^j ≤ m) (hu : m < 3*2^j) :
    High.weight (j+13) (m+2^j*24554) = High.weight j m + 10 := by
  let x := m - 2*2^j
  have hx : x < 2^j := by unfold x; omega
  have hm : m = x + 2^j*2 := by unfold x; omega
  have hb : x + 2^j*8172 < 2^(j+13) := by
    rw [pow_add,show (2:ℕ)^13 = 8192 by decide]
    omega
  have he : m + 2^j*24554 = (x+2^j*8172) + 2^(j+13)*2 := by
    rw [pow_add,show (2:ℕ)^13 = 8192 by decide]
    omega
  have hw : High.weight j m = 2 + ones x := by
    rw [hm]
    exact High.Profile.weight_two hx
  rw [he,High.Profile.weight_two hb,ones_block j x _ hx,
    show ones 8172 = 10 by decide +kernel,hw,add_assoc]

theorem coin_shift (hj : 10 ≤ j) (h : entry cut j m) :
    High.weight (j+13) (m+2^j*24554-3) = High.weight j (m-3) + 10 := by
  obtain ⟨hl,hu⟩ := late hj h
  have : 0 < 2^j := by positivity
  rw [show m+2^j*24554-3 = (m-3)+2^j*24554 by omega]
  exact weight_shift hl (by omega)

theorem threshold_shift (hm : 1 ≤ m) :
    cut.a*2^(j+13) < cut.b*(m+2^j*24554-1) ↔ cut.a*2^j < cut.b*(m-1) := by
  simp only [cut,pow_add,show (2:ℕ)^13 = 8192 by decide]
  omega

theorem distance_shift (hm : 1 ≤ m) :
    cut.b*(m+2^j*24554-1) - cut.a*2^(j+13) = cut.b*(m-1) - cut.a*2^j := by
  simp only [cut,pow_add,show (2:ℕ)^13 = 8192 by decide]
  omega

theorem periodic_step {s : ℕ} (hj : 9+s ≤ j) :
    periodicIndex (j+13) s = ((periodicIndex j s).1+1,(periodicIndex j s).2) := by
  have h₁ : (j+13-(9+s))/13 = (j-(9+s))/13 + 1 := by omega
  have h₂ : (j+13-(9+s))%13 = (j-(9+s))%13 := by omega
  simp only [periodicIndex,h₁,h₂]

theorem index_step (hj : 10 ≤ j) (h : entry cut j m) :
    ∃ (n : ℕ) (b : Fin 3) (a : ℕ), typeIndex j m = .inr (n,b,a) ∧
      typeIndex (j+13) (m+2^j*24554) = .inr (n+1,b,a) := by
  have hl := (late hj h).1
  have : 0 < 2^j := by positivity
  have ht := threshold_shift (j:=j) (m:=m) (by omega)
  unfold typeIndex
  rw [dite_eq_right (by omega),dite_eq_right (by omega),if_congr ht rfl rfl]
  let s := if cut.a*2^j < cut.b*(m-1) then 1 else 0
  refine ⟨(periodicIndex j s).1,(periodicIndex j s).2.1,(periodicIndex j s).2.2,rfl,?_⟩
  exact congrArg Sum.inr (periodic_step (j:=j) (s:=s) (by unfold s; split <;> omega))

private theorem initial_bound : ∀ i : Fin 23, ∀ a : Fin 3,
    let v := High.Profile.candidate cut i.val a.val
    entry cut i.val v → 10*i.val ≤ 13*High.weight i.val v + 38 := by
  decide +kernel

/-- Exact affine level bound, with equality already at level nine. -/
theorem growth (h : entry cut j m) : 10*j ≤ 13*High.weight j m + 38 := by
  induction j using Nat.strong_induction_on generalizing m with
  | h j ih =>
    by_cases hj : j < 23
    · obtain ⟨a,ha,rfl⟩ := High.Profile.candidate_exists h
      exact initial_bound ⟨j,hj⟩ ⟨a,ha⟩ h
    obtain ⟨i,rfl⟩ : ∃ i, j = i+13 := ⟨j-13,by omega⟩
    obtain ⟨v,rfl,hv⟩ := previous (by omega) h
    obtain ⟨hl,hu⟩ := late (by omega) hv
    have := ih i (by omega) hv
    rw [weight_shift (by omega) hu]
    omega

end TypePeriod

theorem label_bound {L j m : ℕ} (h : High.label cut L j m) : j ≤ 10*(L+1) := by
  have := TypePeriod.growth (High.Profile.entry_of_label h)
  rcases h with ⟨h,_⟩ | ⟨_,_,_,_,hw⟩ <;> omega

end UnitDistance.Ihara.Eight
