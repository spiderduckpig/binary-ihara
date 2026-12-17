module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Additive orders and lower bounds

Orders are rational in the normalization of the base field. The value
stored at zero is zero. All statements about lower bounds use the
predicate AtLeast, which treats zero as having infinite order.
-/

namespace Ihara.Ram
noncomputable section
set_option autoImplicit false

structure OrderFn (E : Type) [Field E] where
  v : E → ℚ
  zero : v 0 = 0
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y
  add : ∀ {x y}, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (v x) (v y) ≤ v (x+y)

namespace OrderFn
variable {E : Type} [Field E] (w : OrderFn E)

@[simp] theorem one : w.v 1 = 0 := by
  have h := w.mul (one_ne_zero (α := E)) one_ne_zero
  rw [one_mul] at h
  linarith

@[simp] theorem neg (x : E) : w.v (-x) = w.v x := by
  by_cases hx : x = 0
  · simp [hx]
  have h := w.mul (neg_ne_zero.mpr hx) (neg_ne_zero.mpr hx)
  rw [neg_mul_neg,w.mul hx hx] at h
  linarith

@[simp] theorem inv (x : E) : w.v x⁻¹ = -w.v x := by
  by_cases hx : x = 0
  · simp [hx,w.zero]
  have h := w.mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx,w.one] at h
  linarith

theorem div {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    w.v (x/y) = w.v x - w.v y := by
  rw [div_eq_mul_inv,w.mul hx (inv_ne_zero hy),w.inv,sub_eq_add_neg]

@[simp] theorem pow (x : E) (n : ℕ) : w.v (x^n) = n*w.v x := by
  by_cases hx : x = 0
  · subst x
    cases n <;> simp [w.zero]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,w.mul (pow_ne_zero n hx) hx,ih,Nat.cast_succ]; ring

theorem sub_swap (x y : E) : w.v (x-y) = w.v (y-x) := by
  rw [← w.neg (x-y),neg_sub]

def AtLeast (b : ℚ) (x : E) : Prop := x = 0 ∨ b ≤ w.v x

variable {w} {x y z : E} {a b : ℚ}

theorem AtLeast.le (h : w.AtLeast a x) (hx : x ≠ 0) : a ≤ w.v x :=
  h.resolve_left hx

theorem AtLeast.mono (h : w.AtLeast b x) (ha : a ≤ b) : w.AtLeast a x :=
  h.imp_right (ha.trans ·)

theorem AtLeast.add (hx : w.AtLeast a x) (hy : w.AtLeast a y) :
    w.AtLeast a (x+y) := by
  rcases eq_or_ne x 0 with rfl|h
  · rwa [zero_add]
  rcases eq_or_ne y 0 with rfl|k
  · rwa [add_zero]
  exact or_iff_not_imp_left.mpr fun hn =>
    (le_min (hx.le h) (hy.le k)).trans (w.add h k hn)

theorem AtLeast.neg (hx : w.AtLeast a x) : w.AtLeast a (-x) := by
  simpa only [AtLeast,neg_eq_zero,w.neg] using hx

theorem AtLeast.sub (hx : w.AtLeast a x) (hy : w.AtLeast a y) :
    w.AtLeast a (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem AtLeast.swap (hx : w.AtLeast a (x-y)) : w.AtLeast a (y-x) := by
  rw [← neg_sub]
  exact hx.neg

theorem AtLeast.trans (hx : w.AtLeast a (x-y)) (hy : w.AtLeast a (y-z)) :
    w.AtLeast a (x-z) := by
  simpa only [sub_add_sub_cancel] using hx.add hy

theorem AtLeast.mul (hx : w.AtLeast a x) (hy : w.AtLeast b y) :
    w.AtLeast (a+b) (x*y) := by
  rcases eq_or_ne x 0 with rfl|h
  · exact Or.inl (zero_mul _)
  rcases eq_or_ne y 0 with rfl|k
  · exact Or.inl (mul_zero _)
  exact Or.inr ((add_le_add (hx.le h) (hy.le k)).trans (w.mul h k).ge)

theorem AtLeast.div (hx : w.AtLeast a x) (_hy : y ≠ 0) :
    w.AtLeast (a-w.v y) (x/y) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact hx.mul (Or.inr (w.inv y).ge)

theorem AtLeast.cancel (hx : w.AtLeast (a+w.v y) (x*y)) (hy : y ≠ 0) :
    w.AtLeast a x := by
  simpa [hy] using hx.div hy

theorem AtLeast.pow (hx : w.AtLeast a x) (n : ℕ) : w.AtLeast (n*a) (x^n) := by
  induction n with
  | zero => exact Or.inr (by simp)
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hx

theorem AtLeast.sum {I : Type*} (s : Finset I) {f : I → E}
    (h : ∀ i ∈ s, w.AtLeast a (f i)) : w.AtLeast a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl Finset.sum_empty
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem AtLeast.prod {I : Type*} (s : Finset I) {f : I → E} {d : I → ℚ}
    (h : ∀ i ∈ s, w.AtLeast (d i) (f i)) :
    w.AtLeast (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inr (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem AtLeast.dominant (hy : w.AtLeast a y) (hx : x ≠ 0) (ha : w.v x < a) :
    x+y ≠ 0 ∧ w.v (x+y) = w.v x := by
  have hu : w.AtLeast (w.v x) x := Or.inr le_rfl
  have h : ¬w.AtLeast a x := fun h => ha.not_ge (h.le hx)
  have hn : x+y ≠ 0 := fun hn => h <| by
    rw [eq_neg_of_add_eq_zero_left hn]
    exact hy.neg
  refine ⟨hn,le_antisymm ?_ ((hu.add (hy.mono ha.le)).le hn)⟩
  by_contra! hlt
  have h₁ : w.AtLeast (min a (w.v (x+y))) (x+y) := Or.inr (min_le_right _ _)
  have h₂ := (h₁.sub (hy.mono (min_le_left _ _)))
  rw [add_sub_cancel_right] at h₂
  exact (lt_min ha hlt).not_ge (h₂.le hx)

variable (w)

theorem exact_bound (x : E) : w.AtLeast (w.v x) x := Or.inr le_rfl

theorem zero_bound (b : ℚ) : w.AtLeast b 0 := Or.inl rfl

theorem atLeast_zero {x : E} : w.AtLeast 0 x ↔ 0 ≤ w.v x := by
  exact ⟨fun h => h.elim (fun e => by rw [e,w.zero]) id,Or.inr⟩

theorem regular_mul {x y : E} (hx : w.AtLeast 0 x) (hy : w.AtLeast 0 y) :
    w.AtLeast 0 (x*y) := by simpa only [zero_add] using hx.mul hy

theorem regular_pow {x : E} (hx : w.AtLeast 0 x) (n : ℕ) : w.AtLeast 0 (x^n) := by
  simpa only [mul_zero] using hx.pow n

def ringOfIntegers : Subring E where
  carrier := {x | w.AtLeast 0 x}
  mul_mem' := w.regular_mul
  one_mem' := Or.inr w.one.ge
  add_mem' := AtLeast.add
  zero_mem' := w.zero_bound _
  neg_mem' := AtLeast.neg

end OrderFn
end
end Ihara.Ram
