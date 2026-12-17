module

public import UnitDistance.BinaryTower.Splits
public import UnitDistance.BinaryTower.Fold

@[expose] public section

/-!
# Removing the memo table

Here the defining recurrence is expanded without a dictionary, lookup
tree, zero test on a subpolynomial, or parity reduction. The unrolled
polynomial is normally too large to evaluate. Its equivalence to the
certified table follows by induction, with arbitrary word weights.
-/

namespace UnitDistance.BinaryTower.Trace.Raw
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace EqualModTwo

variable {p q r s : Poly}

theorem refl (p : Poly) : EqualModTwo p p := fun _ _ _ _ => rfl

theorem symm (h : EqualModTwo p q) : EqualModTwo q p :=
  fun A _ twice f => (h A twice f).symm

theorem trans (h : EqualModTwo p q) (g : EqualModTwo q r) : EqualModTwo p r :=
  fun A _ twice f => (h A twice f).trans (g A twice f)

theorem append (h : EqualModTwo p q) (g : EqualModTwo r s) :
    EqualModTwo (p ++ r) (q ++ s) := by
  intro A _ twice f
  simp only [List.map_append,List.sum_append,h A twice f,g A twice f]

theorem flat (h : EqualModTwo p q) (F : ℕ → Poly) :
    EqualModTwo (p.flatMap F) (q.flatMap F) := by
  intro A _ twice f
  have he (l : Poly) :
      ((l.flatMap F).map f).sum = (l.map fun x => ((F x).map f).sum).sum := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
        List.map_cons,List.sum_cons,ih]
  rw [he,he,h A twice]

theorem filter (h : EqualModTwo p q) (F : ℕ → Option ℕ) :
    EqualModTwo (p.filterMap F) (q.filterMap F) := by
  have he (l : Poly) : l.filterMap F = l.flatMap (fun x => (F x).toList) := by
    induction l with
    | nil => rfl
    | cons x xs ih => cases e : F x <;> simp [e,ih]
  rw [he,he]
  exact h.flat _

theorem flat_congr {α : Type} (l : List α) {F G : α → Poly}
    (h : ∀ x ∈ l, EqualModTwo (F x) (G x)) :
    EqualModTwo (l.flatMap F) (l.flatMap G) := by
  induction l with
  | nil => exact refl _
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h _ (by simp)).append (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem product (h : EqualModTwo p q) (g : EqualModTwo r s) (n : ℕ) :
    EqualModTwo (mul n p r) (mul n q s) := by
  unfold mul
  refine (h.flat _).trans (flat_congr _ ?_)
  intro x _
  exact g.filter _

theorem mapped {α : Type} (l : List α) (Q : α → Option Poly) (F : α → Poly)
    (h : ∀ x ∈ l, ∀ w, Q x = some w → EqualModTwo w (F x))
    {v : List Poly} (hv : l.mapM Q = some v) :
    EqualModTwo v.flatten (l.flatMap F) := by
  induction l generalizing v with
  | nil => simp at hv; subst v; exact refl _
  | cons x xs ih =>
    cases hq : Q x with
    | none => simp [List.mapM_cons,hq] at hv
    | some w =>
      cases hx : xs.mapM Q with
      | none => simp [List.mapM_cons,hq,hx] at hv
      | some z =>
        simp [List.mapM_cons,hq,hx] at hv
        subst v
        rw [List.flatten_cons,List.flatMap_cons]
        exact (h _ (by simp) w hq).append
          (ih (fun i hi => h _ (List.mem_cons_of_mem x hi)) hx)

end EqualModTwo

abbrev Oracle := ℕ → ℕ → ℕ → Poly

def contribution (P : Oracle) (f b n : ℕ) (p : Split) : Poly :=
  if p.1 < f ∨ p.1 = b then [] else
    mul n (P f p.1 (n-p.2.2)) (P 0 (b-p.1) (n-p.2.1))

def expand (P : Oracle) (a b n : ℕ) : Poly :=
  (if a &&& b = 0 then [] else P 0 b n) ++
    (splits b n).flatMap (contribution P (if a = 0 then low b else a) b n)

def raw : ℕ → Oracle
  | 0 => fun _ _ _ => []
  | d+1 => fun a b n =>
    match base a b n with
    | some p => p
    | none => expand (raw d) a b n

def rank (a b : ℕ) := 2*b + (if a = 0 then 0 else 1)

theorem low_pos {b : ℕ} (h : b ≠ 0) : 0 < low b := by
  unfold low
  rw [Nat.and_xor_distrib_left,Nat.and_self]
  by_contra! hz
  have he := congrArg (fun k => b ^^^ k) (Nat.eq_zero_of_le_zero hz)
  simp only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero] at he
  have : b &&& (b-1) ≤ b-1 := Nat.and_le_right
  omega

def AgreesBelow (T : Tree) (P : Oracle) (d : ℕ) : Prop :=
  ∀ a b n w, rank a b < d → T.get a b n = some w → EqualModTwo w (P a b n)

theorem term_sound {T : Tree} {P : Oracle} {a b n f : ℕ}
    (ih : AgreesBelow T P (rank a b)) (hf : 0 < f) (p : Split) (hp : p ∈ splits b n)
    (v : Poly) (h : term T.get f b n p = some v) :
    EqualModTwo v (contribution P f b n p) := by
  by_cases hx : p.1 < f ∨ p.1 = b
  · simp [term,hx] at h
    subst v
    simp only [contribution,ite_eq_left hx]
    exact .refl _
  obtain ⟨hw,_,_,_⟩ := ((splits_spec b n).2 p).mp hp
  have h₁ : rank f p.1 < rank a b := by unfold rank; split_ifs <;> omega
  have h₂ : rank 0 (b-p.1) < rank a b := by unfold rank; split_ifs <;> omega
  rw [contribution,ite_eq_right hx]
  cases hu : T.get f p.1 (n-p.2.2) with
  | none => simp [term,hx,hu] at h
  | some x =>
    have hleft := ih _ _ _ _ h₁ hu
    cases x with
    | nil =>
      simp [term,hx,hu] at h
      subst v
      exact hleft.product (.refl _) n
    | cons c cs =>
      cases ht : T.get 0 (b-p.1) (n-p.2.1) with
      | none => simp [term,hx,hu,ht] at h
      | some y =>
        simp [term,hx,hu,ht] at h
        subst v
        exact hleft.product (ih _ _ _ _ h₂ ht) n

theorem step_sound {T : Tree} {P : Oracle} {a b n : ℕ} {q : Poly}
    (ih : AgreesBelow T P (rank a b)) (hb : base a b n = none)
    (h : step T.get a b n = some q) : EqualModTwo q (expand P a b n) := by
  have hz : b ≠ 0 := by rintro rfl; simp [base] at hb
  let f := if a = 0 then low b else a
  have hf : 0 < f := by unfold f; split; exact low_pos hz; omega
  cases hw : (splits b n).mapM (term T.get f b n) with
  | none =>
    unfold f at hw
    by_cases hu : a &&& b = 0
    · simp [step,hu,hw] at h
    · cases hv : T.get 0 b n <;> simp [step,hu,hw,hv] at h
  | some w =>
    have hs := EqualModTwo.mapped _ _ _ (term_sound ih hf) hw
    unfold expand
    unfold f at hw hs
    by_cases hu : a &&& b = 0
    · simp [step,hu,hw] at h
      subst q
      simpa only [ite_eq_left hu,List.nil_append] using hs
    · have ha : a ≠ 0 := by rintro rfl; simp at hu
      cases hv : T.get 0 b n with
      | none => simp [step,hu,hw,hv] at h
      | some v =>
        simp [step,hu,hw,hv] at h
        subst q
        rw [ite_eq_right hu]
        exact (ih 0 b n v (by simp [rank,ha]) hv).append hs

theorem Correct.agrees {T : Tree} (h : Correct T) (d : ℕ) :
    AgreesBelow T (raw d) d := by
  induction d with
  | zero => intro a b n w hlt; omega
  | succ d ih =>
    intro a b n w hlt hg
    rw [raw]
    dsimp only
    rcases h.equation hg with hb | ⟨hb,q,hq,he⟩
    · rw [hb]
      exact .refl _
    · rw [hb]
      exact he.symm.trans (step_sound (fun x y z r hxy => ih x y z r (by omega)) hb hq)

theorem original_rule {S : System} {T : Tree} {C : Cut}
    (h : Correct T) (hc : Translated S T C) (i : ℕ) (hi : i < S.rules.length) :
    let l := (labels C)[i/6]?.getD (0,0)
    let a := 2^(7+l.1)
    let b := l.2*128
    ∀ d, rank a b < d →
      EqualModTwo (S.pieces i 7)
        ((raw d a b 7).flatMap (foldWord l.1 (i%6))) := by
  obtain ⟨w,hw,he⟩ := hc.2.2 i hi
  intro l a b d hd
  exact he.symm.trans ((h.agrees d a b 7 w hd hw).flat _)

end UnitDistance.BinaryTower.Trace.Raw
