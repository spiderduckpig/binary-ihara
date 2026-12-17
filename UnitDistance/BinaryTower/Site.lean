module

public import UnitDistance.BinaryTower.Discount
public import UnitDistance.BinaryTower.Sign

@[expose] public section

/-! A single bound for the filtered image from the certified masks. -/

namespace UnitDistance.BinaryTower.Bill
open Finset Masks Filtered
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Extra coordinates may be charged at nominal cost. -/
def layout (C : Cut) (L : List Row) (N : ℕ) : Prop :=
  (L.map ticket).Nodup ∧ ∀ x ∈ L, x.1 < 6 * (1+C.early.length) ∧
    (original C)[x.1/6]? = some x.2.2.1 ∧ 0 < x.2.1 ∧ Fits x.2.2.2 (range N)

theorem layout_of_checks {C : Cut} {L : List Row} {N count : ℕ}
    (h : tableShape C N count L = true) (hn : (L.map ticket).Nodup)
    (hb : L.all (fun x => decide (x.1 < 6*(1+C.early.length))) = true) : layout C L N := by
  simp only [tableShape,Bool.and_eq_true,List.all_eq_true] at h
  refine ⟨hn,fun x hx => ?_⟩
  have hs := h.1.2 x hx
  have hf := shape_fits _ _ _ hs
  rcases x with ⟨i,r,d,m⟩
  simp only [shape,Bool.and_eq_true,decide_eq_true_eq] at hs
  exact ⟨of_decide_eq_true (List.all_eq_true.mp hb _ hx),hs.1.1,hs.1.2.1,hf⟩

set_option maxRecDepth 16000 in
theorem layout_A : layout cutA rowsA 87 :=
  layout_of_checks shape_A (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
theorem layout_B : layout cutB rowsB 93 :=
  layout_of_checks shape_B (by decide +kernel) (by decide +kernel)

variable {P : Plan}

theorem layout.valid {C : Cut} {L : List Row} {N : ℕ} {J S : Finset ℕ} {a w : ℕ → ℕ}
    (h : layout C L N) (hs : range N ⊆ S) (hw : ∀ i < N, w i = P.degree i)
    (hj : range (6*(1+C.early.length)) ⊆ J)
    (ha : ∀ i < 6*(1+C.early.length), a i = ((original C)[i/6]?).getD 0) :
    Bill.valid P L N J S a w := by
  refine ⟨h.1,hs,hw,fun x hx => ?_⟩
  obtain ⟨hi,he,hr,hf⟩ := h.2 x hx
  exact ⟨hj (mem_range.mpr hi),by rw [ha _ hi,he]; rfl,hr,hf⟩

def level (L : List Row) (i : ℕ) (u : Finset ℕ) : ℕ :=
  (L.toFinset.filter fun x => x.1 = i ∧ Hit x.2.2.2 u).sup fun x => x.2.1

theorem at_depth (L : List Row) (S : Finset ℕ) : Delays L S (level L) := by
  intro x hx u _ hu
  exact le_sup (f := fun x : Row => x.2.1) (mem_filter.mpr ⟨List.mem_toFinset.mpr hx,rfl,hu⟩)

theorem level_attained (L : List Row) (i : ℕ) (u : Finset ℕ) :
    level L i u = 0 ∨ ∃ x ∈ L, x.1 = i ∧ Hit x.2.2.2 u ∧ level L i u = x.2.1 := by
  unfold level
  let T := L.toFinset.filter fun x => x.1 = i ∧ Hit x.2.2.2 u
  by_cases hT : T.Nonempty
  · obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup T hT (fun x => x.2.1)
    obtain ⟨hm,hi,hu⟩ := mem_filter.mp hx
    exact .inr ⟨x,List.mem_toFinset.mp hm,hi,hu,he⟩
  · change T.sup _ = 0 ∨ _
    exact .inl (by rw [not_nonempty_iff_eq_empty.mp hT]; simp)

abbrev Col (J S : Finset ℕ) := ↥J × ↥S.powerset

theorem by_columns (J S : Finset ℕ) (f : ℕ → Finset ℕ → ℚ) :
    (∑ k : Col J S, f k.1.val k.2.val) = ∑ j ∈ J, ∑ u ∈ S.powerset, f j u := by
  rw [Fintype.sum_prod_type]
  change (∑ j ∈ J.attach, ∑ u ∈ S.powerset.attach, f j.val u.val) = _
  simp only [sum_attach]
  exact Finset.sum_attach J (fun j => ∑ u ∈ S.powerset, f j u)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {C : Cut} {N : ℕ} {J S : Finset ℕ} {a w : ℕ → ℕ} {L : List Row}
variable {W : ℕ → Submodule K V} {v : Col J S → V}
variable {before : Col J S → Col J S → Prop}

def shift (a w : ℕ → ℕ) (c : Col J S) := a c.1 + weight w c.2

/-- This is the hypothesis supplied by propagation of leading masks. -/
def Propagates (L : List Row) (a w : ℕ → ℕ) (W : ℕ → Submodule K V)
    (v : Col J S → V) (before : Col J S → Col J S → Prop) : Prop :=
  ∀ c : Col J S, ∀ x ∈ L, x.1 = c.1.val → Hit x.2.2.2 c.2.val →
    v c ∈ W (shift a w c + x.2.1) ⊔ Submodule.span K (v '' {j | before j c})

theorem propagated (h : Propagates L a w W v before) (h0 : Raises W v before (shift a w)) :
    Raises W v before (fun c => shift a w c + level L c.1 c.2) := by
  intro c
  dsimp only
  rcases level_attained L c.1 c.2 with hz | ⟨x,hx,hi,hu,he⟩
  · rw [hz,add_zero]; exact h0 _
  · rw [he]; exact h c x hx hi hu

theorem discounted (h : valid P L N J S a w) (hw : Antitone W) (wf : WellFounded before)
    (h0 : Raises W v before (shift a w)) (hh : Propagates L a w W v before) (M : ℕ) :
    Filtered.mass P.t M (visible W v) ≤ ((∑ i ∈ J, P.t^(a i)) - P.saving L) * total P w S := by
  have hm := raised_discount (a := shift a w) (r := fun c => level L c.1 c.2)
    (propagated hh h0) hw wf P.pos.le P.lt.le M
  have hn : (∑ k : Col J S, P.t^(shift a w k)) = (∑ i ∈ J, P.t^(a i))*total P w S := by
    unfold shift
    rw [by_columns J S (fun j u => P.t^(a j+weight w u)),sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← weight_sum,mul_sum]
    exact sum_congr rfl fun u _ => pow_add _ _ _
  rw [hn] at hm
  unfold shift at hm
  rw [by_columns J S (fun j u => ∑ r ∈ range (level L j u), P.t^(a j+weight w u+r))] at hm
  rw [sub_mul]
  exact hm.trans (sub_le_sub (le_refl _) (savings h (at_depth L S)))

theorem site (h : valid P L N J S a w) (hw : Antitone W) (wf : WellFounded before)
    (h0 : Raises W v before (shift a w)) (hh : Propagates L a w W v before)
    (hn : ∑ i ∈ J, P.t^(a i) ≤ 6*(P.t^2+C.total P.t)) (M : ℕ) :
    Filtered.mass P.t M (visible W v) ≤ P.price C L * total P w S := by
  apply (discounted h hw wf h0 hh M).trans
  apply mul_le_mul_of_nonneg_right ((sub_le_sub hn (le_refl (P.saving L))).trans (le_max_right _ _))
  exact prod_nonneg fun i _ => add_nonneg zero_le_one (pow_nonneg P.pos.le _)

end
end UnitDistance.BinaryTower.Bill
