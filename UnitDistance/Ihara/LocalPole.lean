module

public import UnitDistance.Ihara.ConstantCorrection
public import UnitDistance.Ihara.BinaryCode

@[expose] public section

/-!
# A primitive with a prescribed simple pole

The local parameter z has one pole in the full translation extension.
V is the kernel of a nonzero quadratic character on the inertia subgroup.
The same additive product construction works for subgroups whose lift of
Frobenius translates z. A trace correction handles the unramified part.
-/
namespace UnitDistance.Ihara.Local
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {H B E Γ : Type} [Group H] [Group B] [Fintype B] [Field E] {q : H →* B}
variable [LinearOrderedCommGroupWithZero Γ]

theorem root_mem {C : Subfield E} (V : AddSubgroup E) [Fintype V]
    (hv : ∀ v : V, (v:E) ∈ C) {z : E} (hz : z ∈ C) : rootProduct V z ∈ C :=
  C.prod_mem fun v _ => C.sub_mem hz (hv v)

namespace Trace
variable (T : Trace E q)

/-- On translations, V and a + V are the fibers of the restricted character.
The first two stability requirements say the residue action preserves V
and the nonzero coset. -/
structure Inertia (χ : H → E) (z a : E) (V : AddSubgroup E) : Prop where
  mem : ∀ v : V, (v:E) ∈ T.constants
  mem_a : a ∈ T.constants
  nonzero : a ∉ V
  stable : ∀ g x, T.act g x ∈ V ↔ x ∈ V
  coset : ∀ g, T.act g a - a ∈ V
  translation : ∀ g, T.act g z - z ∈ T.constants
  restriction : ∀ g, q g = 1 →
    (χ g = 0 ∧ T.act g z - z ∈ V) ∨ (χ g = 1 ∧ T.act g z - z - a ∈ V)

variable {T} {χ : H → E} {z a : E} {V : AddSubgroup E} [Fintype V]

theorem Inertia.lift (r : T.Inertia χ z a V)
    (hχ : ∀ g h, χ (g*h) = χ g + T.act g (χ h)) (hc : ∀ g, χ g ∈ T.constants) :
    ∃ c ∈ T.constants, ∀ g, T.act g (primitive V a z + c) = primitive V a z + c + χ g := by
  apply T.correct χ hχ
  · intro g
    rw [primitive_action V (T.act g) (r.stable g) (r.coset g),add_sub_cancel_left]
    exact T.constants.sub_mem (hc _) (T.constants.div_mem
      (root_mem V r.mem (r.translation g)) (root_mem V r.mem r.mem_a))
  · intro g hg
    rw [primitive_action V (T.act g) (r.stable g) (r.coset g),add_sub_cancel_left]
    rcases r.restriction g hg with h | h
    · exact (primitive_zero V a h.2).trans h.1.symm
    · exact (primitive_one V r.nonzero h.2).trans h.1.symm

theorem const_le (ν : Valuation E Γ)
    (h : ∀ c ∈ T.constants, c ≠ 0 → ν c = 1) {b : E} (hb : b ∈ T.constants) : ν b ≤ 1 := by
  by_cases he : b = 0
  · simp [he]
  · exact (h _ hb he).le

theorem Inertia.pole (r : T.Inertia χ z a V)
    (ν : Valuation E Γ) (hν : ∀ c ∈ T.constants, c ≠ 0 → ν c = 1)
    (hz : 1 < ν z) (hχ : ∀ g h, χ (g*h) = χ g + T.act g (χ h))
    (hc : ∀ g, χ g ∈ T.constants) :
    ∃ y : E, (∀ g, T.act g y = y + χ g) ∧ ν y = (ν z)^(Fintype.card V) := by
  obtain ⟨c,hc',hl⟩ := r.lift hχ hc
  refine ⟨primitive V a z + c,hl,?_⟩
  have ha := hν _ (root_mem V r.mem r.mem_a) (mt (root_zero_iff V).mp r.nonzero)
  have hy : ν (primitive V a z) = (ν z)^(Fintype.card V) := by
    rw [primitive,map_div₀,ha,div_one]
    exact root_pole V ν (fun v => const_le ν hν (r.mem v)) hz
  have hgt : 1 < (ν z)^(Fintype.card V) := one_lt_pow₀ hz Fintype.card_pos.ne'
  have hlt : ν c < ν (primitive V a z) := (const_le ν hν hc').trans_lt (hgt.trans_eq hy.symm)
  exact (ν.map_add_eq_of_lt_left hlt).trans hy

theorem invariant_as [CharP E 2] {y : E}
    (h : ∀ g, T.act g y = y + χ g) (hc : ∀ g, χ g = 0 ∨ χ g = 1) (g : H) :
    T.act g (y^2+y) = y^2+y := by
  rw [map_add,map_pow,h,add_pow_char (p:=2)]
  rcases hc g with h0 | h1
  · simp [h0]
  · rw [h1,one_pow,add_add_add_comm,Code.twice,add_zero]

end Trace

theorem pole_AS (ν : Valuation E Γ) {y : E} (hy : 1 < ν y) : ν (y^2+y) = ν y ^ 2 := by
  have he : ν y < ν (y^2) := by
    rw [map_pow]
    simpa only [pow_one] using pow_lt_pow_right₀ hy (by decide : 1 < 2)
  rw [ν.map_add_eq_of_lt_left he,map_pow]

end
end UnitDistance.Ihara.Local
