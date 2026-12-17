module

public import UnitDistance.Ihara.Pairing.Basic
public import Mathlib.Data.Int.LeastGreatest

@[expose] public section

/-!
# A simultaneous denominator for bounded tuples

At an orbit representative use the largest order at most D attained
in its stabilizer field. Its multiplier clears every pole of order at
most D in that field, because the inverse of a nonzero element with
such a pole is itself a candidate. These choices give one equivariant
multiplier, with no freeness assumption on the action.
-/

namespace UnitDistance.Ihara.Pairing
open _root_.Ihara _root_.Ihara.Ram LaurentSeries Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {k E : Type} [Field k] [Field E] [Algebra k⸨X⸩ E]
    [FiniteDimensional k⸨X⸩ E] [IsGalois k⸨X⸩ E] {D : ℚ}

theorem trace_nonneg (hD : TraceBound k⸨X⸩ (order k E) D) : 0 ≤ D := by
  have h : (order k E).AtLeast (-D) 1 := by
    apply hD
    intro y hy
    apply OrderFn.AtLeast.sum
    intro g _
    rw [one_mul, OrderFn.atLeast_zero, order_aut]
    exact (order k E).atLeast_zero.mp hy
  have hh := h.le one_ne_zero
  rwa [OrderFn.one, neg_nonpos] at hh

theorem field_multiplier (L : IntermediateField k⸨X⸩ E) (hD : 0 ≤ D) :
    ∃ u : L, u.val ≠ 0 ∧ (order k E).v u.val ≤ D ∧
      ∀ z : L, (order k E).AtLeast (-D) z.val →
        (order k E).AtLeast 0 (u.val * z.val) := by
  let w := order k E
  let n : ℚ := finrank k⸨X⸩ E
  have hn : 0 < n := by unfold n; exact_mod_cast finrank_pos
  let P (m : ℤ) := ∃ u : L, u.val ≠ 0 ∧ w.v u.val ≤ D ∧ w.v u.val = m / n
  have h0 : P 0 := by
    refine ⟨1, one_ne_zero, ?_, ?_⟩
    · change w.v 1 ≤ D
      rwa [w.one]
    · change w.v 1 = (↑(0 : ℤ) : ℚ) / n
      simp
  have hb : ∃ b : ℤ, ∀ m, P m → m ≤ b := by
    obtain ⟨b,hb⟩ := exists_nat_gt (D*n)
    refine ⟨b, ?_⟩
    rintro m ⟨u,_,hu,he⟩
    rw [he] at hu
    have h := ((div_le_iff₀ hn).mp hu).trans hb.le
    exact_mod_cast h
  obtain ⟨m,⟨u,hu,hd,he⟩,hm⟩ := Int.exists_greatest_of_bdd hb ⟨0,h0⟩
  refine ⟨u, hu, hd, ?_⟩
  intro z hz
  by_cases h : z.val = 0
  · rw [h, mul_zero]
    exact w.zero_bound _
  let l := (Algebra.norm k⸨X⸩ (z.val⁻¹)).order
  have hl : P l := by
    refine ⟨z⁻¹, inv_ne_zero h, ?_, rfl⟩
    change w.v z.val⁻¹ ≤ D
    rw [OrderFn.inv]
    exact neg_le.mp (hz.le h)
  have hv : w.v z.val⁻¹ ≤ w.v u.val := by
    rw [he]
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr (hm l hl)) hn.le
  rw [OrderFn.inv] at hv
  apply w.atLeast_zero.mpr
  rw [w.mul hu h]
  exact neg_le_iff_add_nonneg.mp hv

variable {G : Type} [Group G] (r : Gal(E/k⸨X⸩) →* G)

theorem tuple_multiplier (T : Type) [MulAction G T] (hD : 0 ≤ D) :
    ∃ u : Tuples.space r T, (∀ t, u.val t ≠ 0 ∧ (order k E).v (u.val t) ≤ D) ∧
      ∀ z : Tuples.space r T, (∀ t, (order k E).AtLeast (-D) (z.val t)) →
        ∀ t, (order k E).AtLeast 0 (u.val t * z.val t) := by
  choose a ha using fun j : Tuples.Branch r T =>
    field_multiplier (Tuples.fixed r T (Tuples.point r T j)) hD
  obtain ⟨u,hu⟩ := (Tuples.product r T).surjective a
  have he (j) : u.val (Tuples.point r T j) = (a j).val := by
    rw [← Tuples.product_apply r T u j, hu]
  have move (z : Tuples.space r T) (t : T) :
      ∃ g : Gal(E/k⸨X⸩), u.val t = g (a (Tuples.branch r T t)).val ∧
        z.val t = g (z.val (Tuples.point r T (Tuples.branch r T t))) := by
    obtain ⟨g,hg⟩ := Tuples.covers r T t
    exact ⟨g, by rw [← he, Tuples.action, hg], by rw [Tuples.action, hg]⟩
  refine ⟨u, ?_, ?_⟩
  · intro t
    obtain ⟨g,hg,_⟩ := move u t
    rw [hg, map_ne_zero_iff g g.injective, order_aut]
    exact ⟨(ha _).1, (ha _).2.1⟩
  · intro z hz t
    obtain ⟨g,hg,ht⟩ := move z t
    rw [hg, ht, ← map_mul, OrderFn.atLeast_zero, order_aut]
    exact (order k E).atLeast_zero.mp ((ha _).2.2
      (Tuples.atPoint r T (Tuples.point r T (Tuples.branch r T t)) z) (hz _))

end
end UnitDistance.Ihara.Pairing
