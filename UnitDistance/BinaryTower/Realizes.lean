module

public import UnitDistance.BinaryTower.CodeWords

@[expose] public section

/-! Evaluating the actual truncated multiplication in the raw certificates.
Errors are in the specified additive subgroup. Neither commutativity
nor a choice of normal forms is needed. -/
namespace UnitDistance.BinaryTower.Trace.Raw.Code
open Slope
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

variable {R : Type*} [Ring R] {x : ℕ → R} {W : ℕ → AddSubgroup R}
    {p q : Poly} {u v : R} {n : ℕ}

structure Realizes (W : ℕ → AddSubgroup R) (x : ℕ → R) (n : ℕ) (p : Poly) (u : R) : Prop where
  good : ∀ i ∈ p, Good i
  correct : evaluate x p - u ∈ W (n+1)

namespace Realizes

theorem of_eq (h : ∀ i ∈ p, Good i) (he : evaluate x p = u) : Realizes W x n p u := by
  refine ⟨h,?_⟩
  rw [he,sub_self]
  exact AddSubgroup.zero_mem _

theorem nil : Realizes W x n [] 0 := of_eq (by simp) (by simp [evaluate])

theorem zero (h : u ∈ W (n+1)) : Realizes W x n [] u := by
  refine ⟨by simp,?_⟩
  simpa [evaluate] using (W _).neg_mem h

theorem append (h : Realizes W x n p u) (k : Realizes W x n q v) :
    Realizes W x n (p ++ q) (u+v) := by
  constructor
  · intro w hw
    exact (List.mem_append.mp hw).elim (h.good w) (k.good w)
  rw [evaluate_append,add_sub_add_comm]
  exact (W _).add_mem h.correct k.correct

theorem cons {w : ℕ} (hw : Good w) (h : Realizes W x n q v) :
    Realizes W x n (w::q) (read x w + v) :=
  (of_eq (p:=[w]) (by simpa using hw) (by simp [evaluate])).append h

theorem combine {α : Type*} {l : List α} {F : α → Poly} {f : α → R}
    (hh : ∀ i ∈ l, Realizes W x n (F i) (f i)) :
    Realizes W x n (l.flatMap F) (l.map f).sum := by
  induction l with
  | nil => exact nil
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons]
    exact (hh _ (by simp)).append (ih (fun j hj => hh j (by simp [hj])))

theorem filtered (g : Weights W x) {w : ℕ} (hw : Good w) (h : ∀ i ∈ q, Good i) :
    Realizes W x n (q.filterMap (fun i => if len w + len i ≤ n then some (joinWord w i) else none))
      (read x w * evaluate x q) := by
  induction q with
  | nil => simpa [evaluate] using (nil (x:=x) (W:=W) (n:=n))
  | cons i l ih =>
    have ht := h i (by simp)
    have hh := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have he : evaluate x (i::l) = read x i + evaluate x l := by simp [evaluate]
    rw [he,mul_add,List.filterMap_cons]
    by_cases hc : len w + len i ≤ n
    · simp only [ite_eq_left hc]
      rw [← read_join hw ht]
      exact cons (hw.join ht).1 hh
    · simp only [ite_eq_right hc]
      have hm := g.anti (show n+1 ≤ len w + len i by omega)
        (g.mul (read_mem g w) (read_mem g i))
      exact (zero hm).append hh

theorem truncated (g : Weights W x) (hp : ∀ i ∈ p, Good i) (hq : ∀ i ∈ q, Good i) :
    Realizes W x n (mul n p q) (evaluate x p * evaluate x q) := by
  induction p with
  | nil => simpa [evaluate,mul] using (nil (x:=x) (W:=W) (n:=n))
  | cons i l ih =>
    have ht := hp i (by simp)
    have hh := ih (fun j hj => hp j (List.mem_cons_of_mem _ hj))
    have he : evaluate x (i::l) = read x i + evaluate x l := by simp [evaluate]
    rw [he,add_mul]
    exact (filtered g ht hq).append hh

theorem weaken (h : Realizes W x n p u) (k : u-v ∈ W (n+1)) : Realizes W x n p v := by
  have ht := (W _).add_mem h.correct k
  rw [sub_add_sub_cancel] at ht
  exact ⟨h.good,ht⟩

theorem product (g : Weights W x) {i j : ℕ} (hl : i+j ≤ n)
    (hp : Realizes W x (n-j) p u) (hq : Realizes W x (n-i) q v)
    (hu : u ∈ W i) (hv : v ∈ W j) : Realizes W x n (mul n p q) (u * v) := by
  have he : evaluate x p ∈ W i := by
    have ht := (W _).add_mem (g.anti (by omega : i ≤ n-j+1) hp.correct) hu
    rwa [sub_add_cancel] at ht
  have h₁ := g.anti (show n+1 ≤ i+(n-i+1) by omega) (g.mul he hq.correct)
  have h₂ := g.anti (show n+1 ≤ n-j+1+j by omega) (g.mul hp.correct hv)
  have hh := (W _).add_mem h₁ h₂
  rw [mul_sub,sub_mul,sub_add_sub_cancel] at hh
  exact (truncated g hp.good hq.good).weaken hh

end Realizes
end
end UnitDistance.BinaryTower.Trace.Raw.Code
