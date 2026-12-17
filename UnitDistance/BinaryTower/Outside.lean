module

public import UnitDistance.BinaryTower.Forbidden

@[expose] public section

/-!
# Passing from the Taylor identity to the full off-slope ideal

The scale parameter allows arbitrarily fine dyadic denominators in
the nonlinear terms. There is no well-founded induction on a dyadic
weight. Instead both factors lie in the augmentation ideal and one
has forbidden slope, gaining a power at every step.
-/
namespace UnitDistance.BinaryTower.Slope
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {R : Type*} [Ring R]

/-- The two factors are expressed in the same finer grid. The extra
u-degree from the substitution can only increase the total. -/
def Terms (Q : ℕ → ℕ → ℕ → R) (a c b : ℕ) : Set R :=
  {x | ∃ d p u v y z : ℕ, 0 < p ∧ 0 < u ∧ 0 < v ∧ u+v ≤ (a+c)*p ∧
      y+z=b*p ∧ x = Q d u y * Q d v z}

structure Taylor (C : Cut) (Q : ℕ → ℕ → ℕ → R) : Prop where
  kept : ∀ d, Kept C (Q d)
  coefficient : ∀ d a c b, 0 < a → 0 < c → C.a*(a+c) < C.b*b →
    lhs (fun i => Q d i b) a c - (if bit c b then Q d a b else 0) ∈
      AddSubgroup.closure (Terms Q a c b)

structure Precision (W : ℕ → AddSubgroup R) (Q : ℕ → ℕ → ℕ → R) : Prop where
  aug : ∀ d a b, 0 < a → Q d a b ∈ W 1
  left : ∀ n x y, x ∈ W n → y ∈ W 1 → x*y ∈ W (n+1)
  right : ∀ n x y, x ∈ W 1 → y ∈ W n → x*y ∈ W (n+1)

variable {Q : ℕ → ℕ → ℕ → R} {C : Cut} {W : ℕ → AddSubgroup R}

theorem Kept.map {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    {q : ℕ → ℕ → A} (h : Kept C q) (f : A →+ B) :
    Kept C (fun i j => f (q i j)) where
  odd := fun i m h₁ h₂ => by rw [h.odd _ _ h₁ h₂,map_zero]
  square := fun i => by rw [h.square,map_zero]
  sparse := fun i j m hj hm hh hs => by rw [h.sparse i j m hj hm hh hs,map_zero]

theorem Terms.gain (h : Precision W Q) {n a c b : ℕ}
    (hh : ∀ d u y, 0 < u → C.a*u < C.b*y → Q d u y ∈ W n)
    (hs : C.a*(a+c) < C.b*b) :
    AddSubgroup.closure (Terms Q a c b) ≤ W (n+1) := by
  rw [AddSubgroup.closure_le]
  rintro _ ⟨d,p,u,v,y,z,hp,hu,hv,ht,he,rfl⟩
  by_cases hy : C.a*u < C.b*y
  · exact h.left _ _ _ (hh d u y hu hy) (h.aug d v z hv)
  have hz : C.a*v < C.b*z := by
    have hl : C.a*(u+v) < C.b*(y+z) := by
      rw [he,← Nat.mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ht) (by
        rw [← Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right hs hp)
    rw [Nat.mul_add,Nat.mul_add] at hl
    omega
  exact h.right _ _ _ (h.aug d u y hu) (hh d v z hv hz)

theorem all_precisions (h : Taylor C Q) (g : Precision W Q) (n : ℕ) :
    ∀ d a b, 0 < a → C.a*a < C.b*b → Q d a b ∈ W (n+1) := by
  induction n with
  | zero => exact fun d a b ha _ => g.aug d a b ha
  | succ n ih =>
    intro d a b ha hb
    let f := QuotientAddGroup.mk' (W (n+1+1))
    have hl : Linear C (fun i j => f (Q d i j)) := by
      intro u v y hu hv hxy
      have he := Terms.gain g ih hxy (h.coefficient d u v y hu hv hxy)
      have hk := (QuotientAddGroup.eq_zero_iff _).mpr he
      change f (_ - _) = 0 at hk
      rw [map_sub,sub_eq_zero] at hk
      simpa only [lhs,map_sum,apply_ite f,map_zero] using hk
    exact (QuotientAddGroup.eq_zero_iff _).mp (forbidden ((h.kept d).map f) hl ha hb)

theorem vanishes (h : Taylor C Q) (g : Precision W Q) {n : ℕ} (hn : W (n+1) = ⊥)
    {d a b : ℕ} (ha : 0 < a) (hb : C.a*a < C.b*b) : Q d a b = 0 := by
  have hv := all_precisions h g n d a b ha hb
  rwa [hn,AddSubgroup.mem_bot] at hv

end UnitDistance.BinaryTower.Slope
