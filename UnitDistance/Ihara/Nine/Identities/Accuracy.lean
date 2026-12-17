module

public import UnitDistance.Ihara.Nine.Identities.Product

@[expose] public section

/-! Evaluation of the paired certificate on an arbitrary filtered ring.
In each interior product we request only the precision left over after
subtracting the popcount of the other exponent. -/

namespace UnitDistance.Ihara.Nine.Identities.Fast
open UnitDistance.BinaryTower Slope Finset
open Trace (Poly)
open Trace.Raw (low Split splits splits_spec Query mul)
open Trace.Raw.Code (Realizes shortList at_letter evaluate evaluate_append)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
noncomputable section

variable {A : Type} [Ring A] {W : ℕ → AddSubgroup A} {x : ℕ → A}
    {a b n d : ℕ} {T : Tree} {p : Poly}

def summand (x : ℕ → A) (a b i : ℕ) :=
  if 0 < i ∧ i < b ∧ useLeft a b i then pc x i * inv x (b-i) else 0

theorem sum_splits (x : ℕ → A) (a b n : ℕ) :
    ((splits b n).map (fun p => summand x a b p.1)).sum =
      ∑ i ∈ shortList b n, summand x a b i := by
  rw [← List.sum_toFinset _ (splits_spec b n).1]
  refine sum_bij (fun p _ => p.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hl,he,ht,hk⟩ := ((splits_spec b n).2 p).mp (List.mem_toFinset.mp hp)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  · intro p hp q hq he
    obtain ⟨_,h₁,h₂,_⟩ := ((splits_spec b n).2 p).mp (List.mem_toFinset.mp hp)
    obtain ⟨_,h₃,h₄,_⟩ := ((splits_spec b n).2 q).mp (List.mem_toFinset.mp hq)
    exact Prod.ext he (Prod.ext (by rw [h₁,h₃,he]) (by rw [h₂,h₄,he]))
  · intro i hi
    obtain ⟨hl,hk⟩ := mem_filter.mp hi
    exact ⟨(i,ones i,ones (b-i)),List.mem_toFinset.mpr (((splits_spec b n).2 _).mpr
      ⟨Nat.le_of_lt_succ (mem_range.mp hl),rfl,rfl,hk⟩),rfl⟩

theorem sum_full (x : ℕ → A) (a b : ℕ) :
    ∑ i ∈ range (b+1), summand x a b i = middle x b (useLeft a b) := by
  rw [sum_range_succ,show summand x a b b = 0 by simp [summand],add_zero,middle]
  refine sum_congr rfl (fun i hi => ?_)
  simp [summand,mem_range.mp hi]

theorem prune (g : Weights W x) (a b n : ℕ) :
    ((splits b n).map (fun p => summand x a b p.1)).sum -
      middle x b (useLeft a b) ∈ W (n+1) := by
  let π := QuotientAddGroup.mk' (W (n+1))
  rw [sum_splits,← sum_full]
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change π (_ - _) = 0
  rw [map_sub,sub_eq_zero,map_sum,map_sum]
  apply sum_subset (filter_subset _ _)
  intro i hi ht
  have hh : ¬ ones i + ones (b-i) ≤ n := fun he => ht (mem_filter.mpr ⟨hi,he⟩)
  rw [summand]
  split
  · exact (QuotientAddGroup.eq_zero_iff _).mpr
      (g.anti (by omega : n+1 ≤ ones i + ones (b-i)) (g.mul (g.both i).1 (inv_depth g _)))
  exact map_zero _

def rank (a b : ℕ) := 2*b + (if a ≤ 1 then 0 else 1)

def Accurate (W : ℕ → AddSubgroup A) (x : ℕ → A) (T : Tree) (d : ℕ) :=
  ∀ a b n p, rank a b < d → 0 < b → b < 2^32 → T.get a b n = some p →
    Realizes W x n p (target x a b)

theorem term_sound (g : Weights W x) (ih : Accurate W x T d)
    (hr : rank a b < d+1) (hb : b < 2^32) (s : Split) (hs : s ∈ splits b n)
    (w : Poly) (hw : term T.get a b n s = some w) :
    Realizes W x n w (summand x a b s.1) := by
  obtain ⟨hl,he,ht,hk⟩ := ((splits_spec b n).2 s).mp hs
  by_cases h : 0 < s.1 ∧ s.1 < b ∧ useLeft a b s.1
  · rw [summand,ite_eq_left h]
    have h₁ : rank 0 s.1 < d := by unfold rank at *; split_ifs <;> omega
    have h₂ : rank 1 (b-s.1) < d := by unfold rank at *; split_ifs <;> omega
    cases hu : T.get 0 s.1 (n-s.2.2) with
    | none => simp [term,h,hu] at hw
    | some u =>
      have hp := ih _ _ _ _ h₁ h.1 (by omega) hu
      change Realizes W x _ u (pc x s.1) at hp
      cases u with
      | nil =>
        simp [term,h,hu] at hw
        subst w
        apply Realizes.zero
        have hz := hp.correct
        rw [show evaluate x [] = 0 from rfl,zero_sub] at hz
        exact g.anti (show n+1 ≤ (n-s.2.2+1)+ones (b-s.1) by omega)
          (g.mul ((W _).neg_mem_iff.mp hz) (inv_depth g _))
      | cons v vs =>
        cases hy : T.get 1 (b-s.1) (n-s.2.1) with
        | none => simp [term,h,hu,hy] at hw
        | some y =>
          have hv := ih _ _ _ _ h₂ (by omega) (by omega) hy
          change Realizes W x _ y (inv x (b-s.1)) at hv
          simp [term,h,hu,hy] at hw
          subst w
          rw [ht] at hp
          rw [he] at hv
          exact Realizes.product g (i:=ones s.1) (j:=ones (b-s.1)) (by omega)
            hp hv (g.both _).1 (inv_depth g _)
  · simp [term,h] at hw
    subst w
    rw [summand,ite_eq_right h]
    exact Realizes.nil

theorem mapped {α : Type} (l : List α) (Q : α → Option Poly) (f : α → A)
    (h : ∀ s ∈ l, ∀ w, Q s = some w → Realizes W x n w (f s))
    {v : List Poly} (hv : l.mapM Q = some v) :
    Realizes W x n v.flatten (l.map f).sum := by
  induction l generalizing v with
  | nil => simp at hv; subst v; exact Realizes.nil
  | cons s l ih =>
    cases hq : Q s with
    | none => simp [List.mapM_cons,hq] at hv
    | some w =>
      cases hz : l.mapM Q with
      | none => simp [List.mapM_cons,hq,hz] at hv
      | some z =>
        simp [List.mapM_cons,hq,hz] at hv
        subst v
        rw [List.flatten_cons,List.map_cons,List.sum_cons]
        exact (h _ (by simp) w hq).append
          (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) hz)

theorem start_sound (ih : Accurate W x T d) (hr : rank a b < d+1)
    (hp : 0 < b) (hb : b < 2^32) (hs : start T.get a b n = some p) :
    Realizes W x n p (leading x a b) := by
  by_cases ha : a ≤ 1
  · simp only [start,ite_eq_left ha,Option.some.injEq] at hs
    subst p
    rw [leading,ite_eq_left ha,initial]
    split
    next he => exact at_letter hp he hb
    exact Realizes.nil
  rw [start,ite_eq_right ha] at hs
  rw [leading,ite_eq_right ha]
  by_cases h : bit a b
  · rw [ite_eq_left h] at hs ⊢
    have hh : rank 0 b < d := by
      rw [rank,ite_eq_right ha] at hr
      rw [rank,ite_eq_left (by decide : 0 ≤ 1)]
      omega
    exact ih _ _ _ _ hh hp hb hs
  simp only [ite_eq_right h,Option.some.injEq] at hs
  subst p
  rw [ite_eq_right h]
  exact Realizes.nil

variable [CharP A 2]

theorem step_sound (g : Weights W x) (ih : Accurate W x T d) (hr : rank a b < d+1)
    (hp : 0 < b) (hb : b < 2^32) (hs : step T.get a b n = some p) :
    Realizes W x n p (target x a b) := by
  cases hl : start T.get a b n with
  | none => simp [step,hl] at hs
  | some l =>
    cases hq : (splits b n).mapM (term T.get a b n) with
    | none => simp [step,hl,hq] at hs
    | some q =>
      simp [step,hl,hq] at hs
      subst p
      have hh := mapped (n:=n) (splits b n) _ (fun p => summand x a b p.1)
        (term_sound g ih hr hb) hq
      rw [target_eq x a hp]
      exact (start_sound ih hr hp hb hl).append (hh.weaken (prune g a b n))

theorem accurate (g : Weights W x) (h : Correct T) (d : ℕ) : Accurate W x T d := by
  induction d with
  | zero => intro a b n p hr; omega
  | succ d ih =>
    intro a b n p hr hp hb hg
    unfold Tree.get at hg
    split at hg
    next he =>
      cases hg
      rw [he.1,target,ite_eq_left rfl]
      exact at_letter hp he.2 hb
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp hg
    obtain ⟨rfl,rfl,rfl,hc⟩ := Tree.found h he
    unfold Entry.check at hc
    cases hs : step T.get e.a e.b e.n with
    | none => simp [hs] at hc
    | some q =>
      simp only [hs,Bool.and_eq_true,List.all_eq_true] at hc
      have hz : evaluate x (q ++ e.words) = 0 :=
        DirectCode.matches_sound Slope.twice (Trace.Raw.Code.read x) hc.2
      rw [evaluate_append] at hz
      refine ⟨fun w hw => DirectCode.word_ok (hc.1 w hw),?_⟩
      rw [← add_right_cancel (hz.trans (twice (evaluate x e.words)).symm)]
      exact (step_sound g ih hr hp hb hs).correct

end
end UnitDistance.Ihara.Nine.Identities.Fast
