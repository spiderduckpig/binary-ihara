module

public import UnitDistance.Ihara.Seed
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic

@[expose] public section

/-!
# Exact valuations of the five integral generators

A valuation is written multiplicatively. The residue test for an element
a + b y uses a multiple of the previous uniformizer in a, a unit in b,
and the strict inequality between consecutive uniformizer values.
-/
namespace UnitDistance.Ihara.Seed
open Code
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {x : K} {ν : Valuation K Γ}

/-- The value of the new uniformizer is a strict square root of the old one. -/
structure Step (ν : Valuation K Γ) (y : K) (δ : Γ) : Prop where
  pos : 0 < ν y
  small : ν y < 1
  sq : (ν y)^2 = δ
  rise : δ < ν y

theorem step {c l y : K} {δ : Γ} (hδ : 0 < δ) (hs : δ < 1)
    (hc : ν c = δ) (hl : ν l ≤ δ) (hy : y^2 = c + l*y) : Step ν y δ := by
  have small : ν y < 1 := by
    by_contra! h
    have hlt : ν (l*y) < ν y := by
      rw [map_mul]
      exact mul_lt_of_lt_one_left (zero_lt_one.trans_le h) (hl.trans_lt hs)
    have hbad : (ν y)^2 < ν y := by
      rw [← map_pow,hy]
      exact ν.map_add_lt (hc.trans_lt (hs.trans_le h)) hlt
    exact (le_self_pow₀ h (by decide : 2 ≠ 0)).not_gt hbad
  have hlt : ν (l*y) < ν c := by
    rw [map_mul,hc]
    exact (mul_le_mul_of_nonneg_right hl zero_le).trans_lt (mul_lt_of_lt_one_right hδ small)
  have hsquare : (ν y)^2 = δ := by
    rw [← map_pow,hy,ν.map_add_eq_of_lt_left hlt,hc]
  have hp : 0 < ν y := by
    by_contra! hn
    have he := le_antisymm hn zero_le
    rw [he,zero_pow (by decide : 2 ≠ 0)] at hsquare
    exact hδ.ne hsquare
  refine ⟨hp,small,hsquare,?_⟩
  rw [← hsquare,pow_two]
  exact mul_lt_of_lt_one_right hp small

/-- A small part of the information in an integral basis. Only the reduction
to its first coordinate modulo the preceding uniformizer is used. -/
structure Residues {C : Type} (ν : Valuation K Γ) (e : C → K)
    (index : C → ℕ) (δ : Γ) : Prop where
  bound : ∀ a, ν (e a) ≤ 1
  div : ∀ a, divisible (index a) → ν (e a) ≤ δ
  unit : ∀ a, unitMod (index a) → ν (e a) = 1

theorem eval_bound (hx : ν x ≤ 1) (a : ℕ) : ν (eval x a) ≤ 1 := by
  induction a using Nat.binaryRec with
  | zero => simp
  | bit b a ih =>
    rw [eval_bit]
    apply ν.map_add_le
    · cases b <;> simp
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le ih).trans hx

variable [CharP K 2]

theorem base_residues (hx : ν x ≤ 1) (hd : ν (D x) < 1) :
    Residues ν (eval x) id (ν (D x)) := by
  refine ⟨eval_bound hx,?_,?_⟩
  · intro a ha
    obtain ⟨q,hq⟩ := ha
    change carry 11 q = a at hq
    rw [← hq,eval_carry,evalD,map_mul]
    exact mul_le_of_le_one_right zero_le (eval_bound hx _)
  · intro a ha
    obtain ⟨b,q,hb⟩ := ha
    have he := congrArg (eval x) hb
    simp only [id_eq,eval_add,eval_carry,evalD,eval_one] at he
    refine le_antisymm (eval_bound hx _) (le_of_not_gt ?_)
    intro h
    have hh : ν (eval x a * eval x b + D x * eval x q) < 1 := by
      apply ν.map_add_lt
      · rw [map_mul]
        exact (mul_le_of_le_one_right zero_le (eval_bound hx _)).trans_lt h
      · rw [map_mul]
        exact (mul_le_of_le_one_right zero_le (eval_bound hx _)).trans_lt hd
    rw [he,map_one] at hh
    exact lt_irrefl _ hh

namespace Residues
variable {C : Type} {e : C → K} {i : C → ℕ} {δ : Γ} {y : K}

theorem extend (h : Residues ν e i δ) (s : Step ν y δ) :
    Residues ν (pair e y) (fun a => i a.1) (ν y) := by
  have high (b : C) : ν (e b * y) ≤ ν y := by
    rw [map_mul]
    exact mul_le_of_le_one_left zero_le (h.bound b)
  refine ⟨fun a => ν.map_add_le (h.bound _) ((high _).trans s.small.le),?_,?_⟩
  · exact fun a ha => ν.map_add_le ((h.div _ ha).trans s.rise.le) (high _)
  · intro a ha
    have hu : ν (e a.1) = 1 := h.unit _ ha
    have hlt : ν (e a.2 * y) < ν (e a.1) := (high _).trans_lt (s.small.trans_eq hu.symm)
    exact (ν.map_add_eq_of_lt_left hlt).trans hu

theorem leading (h : Residues ν e i δ) (s : Step ν y δ) (c : C × C)
    (ha : divisible (i c.1)) (hb : unitMod (i c.2)) : ν (pair e y c) = ν y := by
  have high : ν (e c.2 * y) = ν y := by rw [map_mul,h.unit _ hb,one_mul]
  have hlt : ν (e c.1) < ν (e c.2 * y) :=
    ((h.div _ ha).trans_lt s.rise).trans_eq high.symm
  exact (ν.map_add_eq_of_lt_right hlt).trans high

end Residues

namespace Roots

structure Orders (a : Roots x) (ν : Valuation K Γ) : Prop where
  w : Step ν a.w (ν (D x))
  u : Step ν a.u (ν a.w)
  v : Step ν a.v (ν a.u)
  r : Step ν a.r (ν a.v)
  s : Step ν a.s (ν a.r)

theorem orders (a : Roots x) (hx : ν x ≤ 1) (hd : ν (D x) < 1) : Orders a ν := by
  have e := base_residues hx hd
  have hD := ν.pos_iff.mpr a.hd
  have hb : ν (B x) = 1 := by
    rw [← evalB]
    exact e.unit 6 unit0
  have hw := step hD hd (show ν (D x * B x) = ν (D x) by rw [map_mul,hb,mul_one])
    le_rfl a.hw
  have hu := step hw.pos hw.small (e.leading hw c1 div1 unit1) hw.rise.le a.hu
  have e' := e.extend hw
  have hv := step hu.pos hu.small (e'.leading hu c2 div2 unit2)
    (hw.rise.trans hu.rise).le a.hv
  have e'' := e'.extend hu
  have hr := step hv.pos hv.small (e''.leading hv c3 div3 unit3)
    (hu.rise.trans hv.rise).le a.hr
  have e''' := e''.extend hv
  have hs := step hr.pos hr.small (e'''.leading hr c4 div4 unit4)
    (hv.rise.trans hr.rise).le a.hs
  exact ⟨hw,hu,hv,hr,hs⟩

variable {a : Roots x}

theorem Orders.power (h : Orders a ν) : (ν a.s)^32 = ν (D x) := by
  rw [← h.w.sq,← h.u.sq,← h.v.sq,← h.r.sq,← h.s.sq]
  simp only [← pow_mul]

/-- The product of the five formal derivatives in the top field. -/
def derivativeProduct (a : Roots x) := D x ^ 3 * a.w * a.u

theorem Orders.derivatives (h : Orders a ν) :
    ν a.derivativeProduct = (ν a.s)^120 := by
  rw [derivativeProduct,map_mul,map_mul,map_pow,← h.w.sq,← h.u.sq,← h.v.sq,
    ← h.r.sq,← h.s.sq]
  simp only [← pow_mul,← pow_add]

end Roots
end
end UnitDistance.Ihara.Seed
