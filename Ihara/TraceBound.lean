module

public import Ihara.OrderBound
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

/-!
# Trace duality from separation of automorphisms

For each nonidentity automorphism h choose an integral aₕ that it
moves. Multiply the g term of a trace by g(aₕ)-h(aₕ), for all h.
The integral trace tests survive these operations. The surviving
identity term gives an order bound for the original element.
-/

namespace Ihara.Ram
noncomputable section
set_option autoImplicit false
open Finset OrderFn
open scoped Classical

variable {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]

def TraceBound (F : Type) [Field F] [Algebra F L] [FiniteDimensional F L]
    (w : OrderFn L) (b : ℚ) : Prop :=
  ∀ x : L, (∀ y : L, w.AtLeast 0 y → w.AtLeast 0 (∑ g : Gal(L/F), g (x*y))) →
    w.AtLeast (-b) x

variable {w : OrderFn L} (a : Gal(L/F) → L)

theorem trace_weighted (ha : ∀ g, w.AtLeast 0 (a g)) (hb : ∀ g : Gal(L/F), w.AtLeast 0 (g (a g)))
    (x : L) (hx : ∀ y : L, w.AtLeast 0 y → w.AtLeast 0 (∑ g : Gal(L/F), g (x*y)))
    (s : Finset Gal(L/F)) (y : L) (hy : w.AtLeast 0 y) :
    w.AtLeast 0 (∑ g : Gal(L/F), g (x*y) * ∏ h ∈ s, (g (a h) - h (a h))) := by
  induction s using Finset.induction_on generalizing y with
  | empty => simpa using hx y hy
  | @insert h s hs ih =>
    have hu := ih (y*a h) (w.regular_mul hy (ha h))
    have hv := w.regular_mul (ih y hy) (hb h)
    convert hu.sub hv using 1
    rw [sum_mul,← sum_sub_distrib]
    refine sum_congr rfl (fun g _ => ?_)
    rw [prod_insert hs,← mul_assoc x y (a h),map_mul g (x*y) (a h)]
    ring

theorem sum_orders {I : Type} {f : I → L} (s : Finset I) (h : ∀ i ∈ s, f i ≠ 0) :
    w.v (∏ i ∈ s, f i) = ∑ i ∈ s, w.v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs := fun j hj => h j (mem_insert_of_mem hj)
    rw [prod_insert hi,sum_insert hi,w.mul (h i (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr hs),ih hs]

theorem trace_bound_of_separators (ha : ∀ g, w.AtLeast 0 (a g))
    (hb : ∀ g : Gal(L/F), w.AtLeast 0 (g (a g))) (hn : ∀ g ≠ 1, a g ≠ g (a g))
    {b : ℚ} (hcost : ∑ g : Gal(L/F), w.v (a g-g (a g)) ≤ b) : TraceBound F w b := by
  intro x hx
  by_cases h : x = 0
  · exact Or.inl h
  let s := (univ : Finset Gal(L/F)).erase 1
  let v (g : Gal(L/F)) := a g-g (a g)
  have hu := trace_weighted a ha hb x hx s 1 (Or.inr w.one.ge)
  rw [sum_eq_single 1,mul_one] at hu
  · change w.AtLeast 0 (x * ∏ g ∈ s, v g) at hu
    have hv (g : Gal(L/F)) (hg : g ∈ s) : v g ≠ 0 :=
      sub_ne_zero.mpr (hn _ (mem_erase.mp hg).1)
    have hv' := prod_ne_zero_iff.mpr hv
    have he := hu.le (mul_ne_zero h hv')
    rw [w.mul h hv',sum_orders s hv] at he
    have hc : (∑ g ∈ s, w.v (v g)) ≤ b := by
      have hz : w.v (v 1) = 0 := (congrArg w.v (sub_self (a 1))).trans w.zero
      have hm := sum_erase_add univ (fun g => w.v (v g)) (mem_univ (1 : Gal(L/F)))
      rw [hz,add_zero] at hm
      exact hm.le.trans hcost
    exact Or.inr (by linarith)
  · intro g _ hg
    rw [prod_eq_zero (mem_erase.mpr ⟨hg,mem_univ _⟩) (sub_self (g (a g))),mul_zero]
  · exact fun h => False.elim (h (mem_univ _))

theorem TraceBound.enlarge {b c : ℚ} (h : TraceBound F w b) (hc : b ≤ c) :
    TraceBound F w c := fun x hx => (h x hx).mono (neg_le_neg hc)

end
end Ihara.Ram
