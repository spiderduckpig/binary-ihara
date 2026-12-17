module

public import UnitDistance.BinaryTower.Stretch

@[expose] public section

/-! Elementary discrete valuation inequalities. Depths may be scaled by
a denominator. The assigned integer at zero is never used as its order. -/
namespace UnitDistance.BinaryTower.Slope
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

structure Depth (E : Type*) [Field E] where
  v : E → ℤ
  one : v 1 = 0
  neg : ∀ x, v (-x) = v x
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y
  add : ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (v x) (v y) ≤ v (x+y)

namespace Depth

variable {E : Type*} [Field E] (D : Depth E)

def Over (k : ℤ) (x : E) : Prop := x ≠ 0 → k ≤ D.v x
def At (k : ℤ) (x : E) : Prop := x ≠ 0 ∧ D.v x = k

theorem cover (x : E) : D.Over (D.v x) x := fun _ => le_rfl
theorem zero (k : ℤ) : D.Over k 0 := fun h => (h rfl).elim
theorem unit : D.At 0 1 := ⟨one_ne_zero,D.one⟩

variable {D} {k m n : ℤ} {x y : E}

theorem At.over (h : D.At m x) : D.Over m x := fun _ => h.2.ge

theorem Over.weaken (h : D.Over m x) (hle : n ≤ m) : D.Over n x :=
  fun hx => hle.trans (h hx)

theorem Over.add (hx : D.Over k x) (hy : D.Over k y) : D.Over k (x+y) := by
  by_cases ha : x = 0
  · rwa [ha,zero_add]
  by_cases hb : y = 0
  · rwa [hb,add_zero]
  exact fun h => (le_min (hx ha) (hy hb)).trans (D.add x y ha hb h)

theorem Over.neg (hx : D.Over k x) : D.Over k (-x) := by
  intro h; rw [D.neg]; exact hx (neg_ne_zero.mp h)

theorem Over.sub (hx : D.Over k x) (hy : D.Over k y) : D.Over k (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem At.neg (hx : D.At k x) : D.At k (-x) :=
  ⟨neg_ne_zero.mpr hx.1,(D.neg x).trans hx.2⟩

theorem Over.mul (hx : D.Over m x) (hy : D.Over n y) : D.Over (m+n) (x*y) := by
  intro h
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
  rw [D.mul x y a b]
  exact add_le_add (hx a) (hy b)

theorem At.mul (hx : D.At m x) (hy : D.At n y) : D.At (m+n) (x*y) :=
  ⟨mul_ne_zero hx.1 hy.1,by rw [D.mul x y hx.1 hy.1,hx.2,hy.2]⟩

theorem Over.pow (hx : D.Over k x) (i : ℕ) : D.Over (i*k) (x^i) := by
  induction i with
  | zero => simpa using D.unit.over
  | succ i ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.mul hx

theorem At.pow (hx : D.At k x) (i : ℕ) : D.At (i*k) (x^i) := by
  induction i with
  | zero => simpa using D.unit
  | succ i ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.mul hx

theorem At.inv (hx : D.At k x) : D.At (-k) x⁻¹ := by
  have hu := inv_ne_zero hx.1
  refine ⟨hu,?_⟩
  have hh := D.mul x x⁻¹ hx.1 hu
  rw [mul_inv_cancel₀ hx.1,D.one,hx.2] at hh
  omega

theorem exact_iff : D.At k x ↔ D.Over k x ∧ ¬ D.Over (k+1) x := by
  constructor
  · intro h; exact ⟨h.over,fun he => by have := he h.1; have := h.2; omega⟩
  rintro ⟨h,he⟩
  unfold Over at he
  push Not at he
  exact ⟨he.1,by have := h he.1; omega⟩

theorem At.add (hx : D.At k x) (hy : D.Over (k+1) y) : D.At k (x+y) := by
  refine exact_iff.mpr ⟨hx.over.add (hy.weaken (by omega)),fun h => ?_⟩
  have hh := h.sub hy
  rw [add_sub_cancel_right] at hh
  exact (exact_iff.mp hx).2 hh

theorem At.sub (hx : D.At k x) (hy : D.Over (k+1) y) : D.At k (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem At.transfer (hx : D.At k x) (h : D.Over (k+1) (x-y)) : D.At k y := by
  simpa only [sub_sub_cancel] using hx.sub h

variable {ι : Type*} {s : Finset ι} {f : ι → E}

theorem over_sum (h : ∀ i ∈ s, D.Over k (f i)) : D.Over k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact D.zero _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem at_sum [DecidableEq ι] {i : ι} (hi : i ∈ s) (h : D.At k (f i))
    (hg : ∀ j ∈ s, j ≠ i → D.Over (k+1) (f j)) : D.At k (∑ j ∈ s, f j) := by
  rw [← add_sum_erase _ _ hi]
  exact h.add (over_sum fun j hj => hg j (mem_erase.mp hj).2 (mem_erase.mp hj).1)

theorem at_prod {a : ι → ℤ} (h : ∀ i ∈ s, D.At (a i) (f i)) :
    D.At (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty]; exact D.unit
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end Depth
end
end UnitDistance.BinaryTower.Slope
