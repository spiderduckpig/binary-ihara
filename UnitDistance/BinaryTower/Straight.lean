module

public import UnitDistance.BinaryTower.Propagation

@[expose] public section

/-!
# Straightening products in a filtered module in characteristic two

At the leading weight the square and commutator of two letters have
at most one factor. All higher-weight errors may have arbitrarily many
factors. A nilpotent action permits elimination of all these errors by
descending induction on weight. This version requires no basis theorem.
-/
namespace UnitDistance.BinaryTower.Bill.PBW
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Finset

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (X : ℕ → V →ₗ[K] V) (w : ℕ → ℕ) (S : Finset ℕ)

def run (r : V) : List ℕ → V
  | [] => r
  | x::xs => X x (run r xs)

def wt (l : List ℕ) := (l.map w).sum
def allowed (l : List ℕ) := ∀ i ∈ l, i ∈ S

theorem run_append (r : V) (x y : List ℕ) : run X r (x++y) = run X (run X r y) x := by
  induction x <;> simp_all only [List.cons_append, List.nil_append,run]

theorem wt_cons (k : ℕ) (l : List ℕ) : wt w (k::l) = w k + wt w l := by simp [wt]

def lower (r : V) (d n : ℕ) : Submodule K V :=
  Submodule.span K (run X r '' {l | allowed S l ∧
    (d < wt w l ∨ d = wt w l ∧ l.length < n)})

structure Restricted : Prop where
  swap : ∀ i ∈ S, ∀ j ∈ S, ∀ r : V,
    X i (X j r) - X j (X i r) ∈ lower X w S r (w i+w j) 2
  square : ∀ i ∈ S, ∀ r : V, X i (X i r) ∈ lower X w S r (w i+w i) 2
  stop : ∃ D, ∀ l : List ℕ, allowed S l → D ≤ wt w l → ∀ r : V, run X r l = 0

variable {X w S} {r : V} {d n : ℕ}

theorem lower_cons {i : ℕ} (h : i ∈ S) :
    lower X w S r d n ≤ (lower X w S r (w i + d) (n+1)).comap (X i) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,⟨ha,hh⟩,rfl⟩
  apply Submodule.subset_span (R := K) (s := run X r '' _)
  refine ⟨i::l,⟨?_,?_⟩,rfl⟩
  · simpa [allowed,h] using ha
  · rw [wt_cons,List.length_cons]; omega

theorem lower_append {l : List ℕ} (hl : allowed S l) :
    lower X w S (run X r l) d n ≤ lower X w S r (d+wt w l) (n+l.length) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨m,⟨ha,hh⟩,rfl⟩
  apply Submodule.subset_span
  refine ⟨m++l,⟨?_,?_⟩,run_append _ _ _ _⟩
  · intro i hi
    exact (List.mem_append.mp hi).elim (ha i) (hl i)
  · rw [List.length_append,show wt w (m++l) = wt w m + wt w l by simp [wt]]
    omega

theorem perm_wt {l m : List ℕ} (hp : l.Perm m) (w : ℕ → ℕ) : wt w l = wt w m :=
  (hp.map w).sum_eq

theorem Restricted.perm (h : Restricted X w S) {l m : List ℕ} (hp : l.Perm m)
    (ha : allowed S l) (r : V) :
    run X r l - run X r m ∈ lower X w S r (wt w l) l.length := by
  induction hp with
  | nil => simp
  | cons i hp ih =>
    obtain ⟨hi,hl⟩ := (show i ∈ S ∧ allowed S _ by simpa [allowed] using ha)
    rw [wt_cons,List.length_cons,run,run,← map_sub]
    exact lower_cons hi (ih hl)
  | swap i j l =>
    obtain ⟨hj,hi,hl⟩ := (show j ∈ S ∧ i ∈ S ∧ allowed S l by simpa [allowed] using ha)
    simp only [run,wt_cons,List.length_cons]
    rw [← add_assoc,show l.length+1+1=2+l.length by omega]
    exact lower_append hl (h.swap j hj i hi _)
  | trans p q ih jh =>
    have h' := jh (fun i hi => ha _ (p.mem_iff.mpr hi))
    rw [← perm_wt p w,← p.length_eq] at h'
    simpa only [sub_add_sub_cancel] using Submodule.add_mem _ (ih ha) h'

theorem has_pair {l : List ℕ} (h : ¬ l.Nodup) :
    ∃ i m, l.Perm (i::i::m) := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    by_cases hi : i ∈ l
    · exact ⟨i,l.erase i,List.Perm.cons i (List.perm_cons_erase hi)⟩
    · obtain ⟨k,m,hp⟩ := ih (by simpa [List.nodup_cons,hi] using h)
      exact ⟨k,i::m,(List.Perm.cons _ hp).trans
        ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))⟩

theorem Restricted.repeat_mem (h : Restricted X w S) {l : List ℕ} (ha : allowed S l)
    (hn : ¬ l.Nodup) (r : V) : run X r l ∈ lower X w S r (wt w l) l.length := by
  obtain ⟨i,m,hp⟩ := has_pair hn
  have hi := ha i (hp.mem_iff.mpr (by simp))
  have hm : allowed S m := fun k hk => ha k (hp.mem_iff.mpr (by simp [hk]))
  have hx : run X r (i::i::m) ∈ lower X w S r (wt w l) l.length := by
    rw [perm_wt hp w,hp.length_eq,wt_cons,wt_cons,← add_assoc,
      show (i::i::m).length = 2 + m.length by simp; omega]
    exact lower_append hm (h.square i hi _)
  simpa only [sub_add_cancel] using Submodule.add_mem _ (h.perm hp ha r) hx

end
end UnitDistance.BinaryTower.Bill.PBW
