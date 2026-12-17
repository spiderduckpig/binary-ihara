module

public import UnitDistance.Ihara.Eight.Rows

@[expose] public section

/-!
# Earlier positions on the integer grid

Only finitely many weights at each top can have nonzero rows. This
makes the spaces at every position finite dimensional even when the
column index is infinite. Telescoping along the weights gives a finite
sum of increments for the passage from one top to the next.
-/
namespace UnitDistance.Ihara.Eight
open Three Ranks Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {K B ι : Type} [Field K] [Ring B] [Algebra K B]
    {F : Flag K B} {x : ℕ → B} {D : ℕ → ℕ → ι → B} {S L i j w v : ℕ} {t : ℚ}

theorem earlier_stable (K : Type) [Field K] [Algebra K B] (D : ℕ → ℕ → ι → B) (S i w : ℕ) :
    RowStable (earlier K D S i w) :=
  RowStable.iSup fun _ => RowStable.iSup fun _ =>
    RowStable.iSup fun _ => RowStable.iSup fun _ => row_stable K _

theorem past_stable (K : Type) [Field K] [Algebra K B] (D : ℕ → ℕ → ι → B) (S i : ℕ) :
    RowStable (past K D S i) :=
  earlier_stable K D S i 0

theorem row_le_earlier (hp : j < i ∨ j = i ∧ v < w) (hv : aboveCut S j v) :
    row K (D j v) ≤ earlier K D S i w :=
  le_iSup_of_le j <| le_iSup_of_le v <| le_iSup_of_le hp <| le_iSup_of_le hv le_rfl

theorem mem_earlier (hp : j < i ∨ j = i ∧ v < w) (hv : aboveCut S j v) :
    D j v ∈ earlier K D S i w := by
  apply row_le_earlier hp hv
  simpa only [one_mul] using mem_row (k:=K) (r:=D j v) 1

theorem row_le_past (hj : j < i) (hv : aboveCut S j v) :
    row K (D j v) ≤ past K D S i :=
  row_le_earlier (.inl hj) hv

theorem mem_past (hj : j < i) (hv : aboveCut S j v) :
    D j v ∈ past K D S i :=
  mem_earlier (.inl hj) hv

theorem earlier_mono (hp : j < i ∨ j = i ∧ v ≤ w) :
    earlier K D S j v ≤ earlier K D S i w := by
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hcut => ?_
  exact row_le_earlier (by omega) hcut

theorem past_mono (h : j ≤ i) : past K D S j ≤ past K D S i :=
  earlier_mono (by omega)

theorem past_zero (K : Type) [Field K] [Algebra K B] (D : ℕ → ℕ → ι → B) (S : ℕ) :
    past K D S 0 = ⊥ := by
  refine bot_unique (iSup_le fun j => iSup_le fun v => iSup_le fun hp => ?_)
  omega

theorem earlier_succ (K : Type) [Field K] [Algebra K B] (D : ℕ → ℕ → ι → B) (S i w : ℕ) :
    earlier K D S i (w+1) =
      if aboveCut S i w then earlier K D S i w ⊔ row K (D i w) else earlier K D S i w := by
  apply le_antisymm
  · refine iSup_le fun j => iSup_le fun v => iSup_le fun hp => iSup_le fun hv => ?_
    by_cases he : j = i ∧ v = w
    · obtain ⟨rfl,rfl⟩ := he
      rw [ite_eq_left hv]
      exact le_sup_right
    have he' : row K (D j v) ≤ earlier K D S i w := row_le_earlier (by omega) hv
    split
    · exact he'.trans le_sup_left
    · exact he'
  · have h : earlier K D S i w ≤ earlier K D S i (w+1) := earlier_mono (by omega)
    split
    next ha => exact sup_le h (row_le_earlier (.inr ⟨rfl,by omega⟩) ha)
    next => exact h

theorem inc_zero_of_mem {R : Submodule K (ι → B)} {b : ι → B}
    (hr : RowStable R) (hb : b ∈ R) : inc F R b t L = 0 := by
  rw [inc,sup_eq_left.mpr (hr.row_le hb),sub_self]

theorem Laws.zero_of_weight (h : Laws F x D S) (hf : Filtered F) (hl : F L = ⊥)
    (hw : L < High.weight i w) : D i w = 0 := by
  funext a
  have ha := hf.anti (show L ≤ High.weight i w - 1 by omega) (mem_W.mp (h.weight i w) a)
  rwa [hl,Submodule.mem_bot] at ha

theorem Laws.zero_of_large (h : Laws F x D S) (hf : Filtered F) (hl : F L = ⊥)
    (hw : (L+1)*2^i ≤ w) : D i w = 0 := by
  apply h.zero_of_weight hf hl
  exact ((Nat.le_div_iff_mul_le (by positivity : 0 < 2^i)).mpr hw).trans (Nat.le_add_right _ _)

/-- No larger weight at this top contributes another row. -/
theorem past_succ (h : Laws F x D S) (hf : Filtered F) (hl : F L = ⊥) (i : ℕ) :
    past K D S (i+1) = earlier K D S i ((L+1)*2^i) := by
  apply le_antisymm
  · refine iSup_le fun j => iSup_le fun v => iSup_le fun hp => iSup_le fun hv => ?_
    by_cases hj : j = i
    · subst j
      by_cases hw : v < (L+1)*2^i
      · exact row_le_earlier (.inr ⟨rfl,hw⟩) hv
      rw [h.zero_of_large hf hl (le_of_not_gt hw)]
      exact (earlier_stable K D _ _ _).row_le (Submodule.zero_mem _)
    exact row_le_earlier (.inl (by omega)) hv
  · exact earlier_mono (.inl (Nat.lt_succ_self _))

/-- The finitely many possible increases at a given top telescope exactly. -/
theorem past_step (h : Laws F x D S) (hf : Filtered F) (hl : F L = ⊥) (i : ℕ) (t : ℚ) :
    cost F (past K D S (i+1)) t L - cost F (past K D S i) t L =
      ∑ w ∈ range ((L+1)*2^i),
        if aboveCut S i w then inc F (earlier K D S i w) (D i w) t L else 0 := by
  rw [past_succ h hf hl]
  generalize (L+1)*2^i = N
  induction N with
  | zero => rw [sum_range_zero,past,sub_self]
  | succ N ih =>
    rw [sum_range_succ,← ih,earlier_succ]
    split
    · unfold inc
      abel
    · rw [add_zero]

variable [FiniteDimensional K B]

private theorem earlier_of_past (hp : FiniteDimensional K (past K D S i)) (w : ℕ) :
    FiniteDimensional K (earlier K D S i w) := by
  induction w with
  | zero => exact hp
  | succ w ih =>
    rw [earlier_succ]
    by_cases ha : aboveCut S i w
    · rw [ite_eq_left ha]
      unfold row
      infer_instance
    · rwa [ite_eq_right ha]

theorem past_finite (h : Laws F x D S) (hf : Filtered F) (hl : F L = ⊥) (i : ℕ) :
    FiniteDimensional K (past K D S i) := by
  induction i with
  | zero =>
    rw [past_zero]
    infer_instance
  | succ i ih =>
    rw [past_succ h hf hl]
    exact earlier_of_past ih _

theorem earlier_finite (h : Laws F x D S) (hf : Filtered F) (hl : F L = ⊥) (i w : ℕ) :
    FiniteDimensional K (earlier K D S i w) :=
  earlier_of_past (past_finite h hf hl i) w

end
end UnitDistance.Ihara.Eight
