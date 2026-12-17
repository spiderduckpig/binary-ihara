module

public import Ihara.OrderBound
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Interpolation at conjugate uniformizers

A polynomial over the valuation ring which is arbitrarily small at
each node gains at least the product of the distances at a test point.
Only a finite precision, determined by the nodes, is needed.
-/

namespace Ihara.Ram.OrderFn
noncomputable section
set_option autoImplicit false

variable {E : Type} [Field E] (w : OrderFn E)

inductive IntegralPoly : (E → E) → Prop where
  | const (c : E) (hc : w.AtLeast 0 c) : IntegralPoly (fun _ => c)
  | var : IntegralPoly id
  | add {p q : E → E} (hp : IntegralPoly p) (hq : IntegralPoly q) :
      IntegralPoly (fun x => p x + q x)
  | mul {p q : E → E} (hp : IntegralPoly p) (hq : IntegralPoly q) :
      IntegralPoly (fun x => p x * q x)

namespace IntegralPoly
variable {w} {p q : E → E} {a b : E}

theorem eval (hp : w.IntegralPoly p) (ha : w.AtLeast 0 a) : w.AtLeast 0 (p a) := by
  induction hp with
  | const _ hc => exact hc
  | var => exact ha
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact w.regular_mul ih ik

theorem sub_const (hp : w.IntegralPoly p) (ha : w.AtLeast 0 a) :
    w.IntegralPoly (fun x => p x - a) := by
  simp only [sub_eq_add_neg]
  exact hp.add (.const _ ha.neg)

theorem factor (hp : w.IntegralPoly p) (ha : w.AtLeast 0 a) :
    ∃ q : E → E, w.IntegralPoly q ∧ ∀ x, p x - p a = q x * (x-a) := by
  induction hp with
  | const c _ => exact ⟨_,.const 0 (w.zero_bound _),fun x => by simp⟩
  | var => exact ⟨_,.const 1 (Or.inr w.one.ge),fun x => by simp⟩
  | add _ _ ih ik =>
    obtain ⟨p,hp,hp'⟩ := ih
    obtain ⟨q,hq,hq'⟩ := ik
    exact ⟨_,hp.add hq,fun x => by rw [add_mul,← hp',← hq']; ring⟩
  | @mul f g hf hg ih ik =>
    obtain ⟨p,hp,hp'⟩ := ih
    obtain ⟨q,hq,hq'⟩ := ik
    refine ⟨_,(hf.mul hq).add (hp.mul (.const _ (hg.eval ha))),fun x => ?_⟩
    calc
      f x * g x - f a * g a = f x * (g x - g a) + (f x - f a) * g a := by ring
      _ = _ := by rw [hq',hp']; ring

end IntegralPoly

theorem interpolation {I : Type} (u : I → E) (b : E) (hb : w.AtLeast 0 b)
    (s : Finset I) (hs : ∀ i ∈ s, w.AtLeast 0 (u i)) (hu : Set.InjOn u s) :
    ∃ c : ℚ, ∀ p, w.IntegralPoly p → (∀ i ∈ s, w.AtLeast c (p (u i))) →
      w.AtLeast (∑ i ∈ s, w.v (b - u i)) (p b) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun p hp _ => by simpa using hp.eval hb⟩
  | @insert i s hi ih =>
    have hi' := hs i (Finset.mem_insert_self i s)
    have hs' (j) (hj : j ∈ s) := hs j (Finset.mem_insert_of_mem hj)
    obtain ⟨c,hc⟩ := ih hs' (hu.mono (by simp))
    let d := ∑ j ∈ s, w.v (b-u j)
    let a := ∑ j ∈ s, w.v (u j-u i)
    let e := max (d+w.v (b-u i)) (c+a)
    refine ⟨e,fun p hp h => ?_⟩
    obtain ⟨q,hq,he⟩ := hp.factor hi'
    have hpi := h i (Finset.mem_insert_self i s)
    have hq' : w.AtLeast d (q b) := by
      apply hc q hq
      intro j hj
      have hn : u j - u i ≠ 0 := sub_ne_zero.mpr (fun he' => hi <|
        (hu (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self i s) he') ▸ hj)
      have ha : w.v (u j-u i) ≤ a := Finset.single_le_sum
        (f := fun j => w.v (u j-u i))
        (fun l hl => w.atLeast_zero.mp ((hs' l hl).sub hi')) hj
      apply AtLeast.cancel (y := u j-u i) _ hn
      rw [← he]
      exact ((h j (Finset.mem_insert_of_mem hj)).sub hpi).mono
        ((add_le_add_right ha c).trans (le_max_right _ _))
    rw [Finset.sum_insert hi,add_comm]
    have hy := hq'.mul (w.exact_bound (b-u i))
    rw [← he] at hy
    exact (hy.add (hpi.mono (le_max_left _ _))) |>.imp
      (fun h => by simpa only [sub_add_cancel] using h)
      (fun h => by simpa only [sub_add_cancel] using h)

end
end Ihara.Ram.OrderFn
