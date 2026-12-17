module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public section

/-!
# Finite normal closure of a conjugacy class of involutions

An elementary bound avoids the use of Schur's theorem. In a shortest
word, a repeated letter can be cancelled after conjugating the intervening
letters. Hence the whole subgroup is covered by words of length at most
the size of the class.
-/
namespace UnitDistance.BinaryTower.Involutions
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

variable {A : Type*} [Group A] {S : Finset A}

structure Closed (S : Finset A) : Prop where
  square : ∀ a ∈ S, a*a=1
  stable : ∀ a ∈ S, ∀ b ∈ S, a*b*a ∈ S

def valid (S : Finset A) (w : List A) := ∀ a ∈ w, a ∈ S

namespace Closed
variable (h : Closed S)
include h

theorem slide {a : A} (ha : a ∈ S) {w : List A} (hw : valid S w) (hm : a ∈ w) :
    ∃ v, valid S v ∧ v.length < w.length ∧ a*w.prod = v.prod := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    rcases List.mem_cons.mp hm with rfl|hm
    · exact ⟨w,fun x hx => hw _ (List.mem_cons_of_mem _ hx),by simp,
        by rw [List.prod_cons,← mul_assoc,h.square _ ha,one_mul]⟩
    · obtain ⟨v,hv,hlt,he⟩ := ih (fun x hx => hw _ (List.mem_cons_of_mem _ hx)) hm
      refine ⟨a*b*a :: v,?_,by simpa using hlt,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact h.stable _ ha _ (hw b (by simp))
        · exact hv _ hx
      rw [List.prod_cons,List.prod_cons,← he,mul_assoc (a*b) a,
        ← mul_assoc a a,h.square a ha,one_mul,mul_assoc]

theorem shorten {w : List A} (hw : valid S w) :
    ∃ v, valid S v ∧ v.Nodup ∧ v.length ≤ w.length ∧ w.prod = v.prod := by
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    cases w with
    | nil => exact ⟨[],hw,List.nodup_nil,Nat.zero_le _,rfl⟩
    | cons a w =>
      have ha := hw a (by simp)
      obtain ⟨v,hv,hd,hl,he⟩ := ih w.length (by simp only [List.length_cons] at hn; omega) (w:=w)
        (fun b hb => hw b (List.mem_cons_of_mem _ hb)) rfl
      rw [List.prod_cons,he]
      by_cases hm : a ∈ v
      · obtain ⟨u,hu,hlt,huv⟩ := h.slide ha hv hm
        rw [huv]
        obtain ⟨z,hz,hzd,hzl,hze⟩ := ih u.length
          (by simp only [List.length_cons] at hn; omega) hu rfl
        exact ⟨z,hz,hzd,by simp only [List.length_cons] at hn; omega,hze⟩
      · refine ⟨a::v,?_,List.nodup_cons.mpr ⟨hm,hd⟩,by simp only [List.length_cons] at hn ⊢; omega,rfl⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact ha
        exact hv x hx

theorem represent {a : A} (ha : a ∈ Subgroup.closure (S : Set A)) :
    ∃ w, valid S w ∧ w.prod = a := by
  induction ha using Subgroup.closure_induction_left with
  | one => exact ⟨[],by simp [valid],rfl⟩
  | mul_left x hx y hy ih =>
    obtain ⟨v,hv,rfl⟩ := ih
    exact ⟨x::v,by simpa [valid] using And.intro (show x ∈ S from hx) hv,rfl⟩
  | inv_mul_cancel x hx y hy ih =>
    have he : x⁻¹ = x := inv_eq_of_mul_eq_one_right (h.square _ hx)
    rw [he]
    obtain ⟨v,hv,rfl⟩ := ih
    exact ⟨x::v,by simpa [valid] using And.intro (show x ∈ S from hx) hv,rfl⟩

end Closed

def words (S : Finset A) : ℕ → Finset A
  | 0 => {1}
  | n+1 => ((insert 1 S) ×ˢ words S n).image (fun p => p.1*p.2)

theorem size (S : Finset A) (n : ℕ) : (words S n).card ≤ (S.card+1)^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,pow_succ']
    apply Finset.card_image_le.trans
    rw [Finset.card_product]
    exact Nat.mul_le_mul (Finset.card_insert_le _ _) ih

theorem bounded {n : ℕ} {w : List A} (hw : valid S w) (hn : w.length ≤ n) :
    w.prod ∈ words S n := by
  induction n generalizing w with
  | zero =>
    rw [show w=[] from List.length_eq_zero_iff.mp (by omega)]
    simp [words]
  | succ n ih =>
    rw [words,Finset.mem_image]
    cases w with
    | nil =>
      refine ⟨(1,1),Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _,?_⟩,one_mul _⟩
      exact ih (w:=[]) hw (Nat.zero_le _)
    | cons a w =>
      exact ⟨(a,w.prod),Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem (hw a (by simp)),
        ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (Nat.le_of_succ_le_succ hn)⟩,rfl⟩

theorem cover (h : Closed S) : (Subgroup.closure (S : Set A) : Set A) ⊆ (words S S.card : Set A) := by
  intro a ha
  obtain ⟨w,hw,rfl⟩ := h.represent ha
  obtain ⟨v,hv,hd,_,he⟩ := h.shorten hw
  rw [he]
  apply bounded hv
  rw [← List.toFinset_card_of_nodup hd]
  exact Finset.card_le_card fun x hx => hv x (List.mem_toFinset.mp hx)

end
end UnitDistance.BinaryTower.Involutions
