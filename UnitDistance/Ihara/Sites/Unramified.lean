module

public import UnitDistance.Ihara.Sites.Basic
public import Ihara.ConstantLocal

@[expose] public section

/-!
# Zero-cost local prescriptions

For an extension of the constant field, every nonidentity automorphism
moves a constant. Every nonzero difference of constants has order zero.
These separators give a trace bound of zero at any unramified degree,
including degree one at the split places.
-/

namespace UnitDistance.Ihara.Sites
open _root_.Ihara _root_.Ihara.Ram LaurentSeries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 2300

theorem constant_order {N E : Type} [Field N] [Finite N] [Field E]
    (w : OrderFn E) (j : N →+* E) (x : N) : w.v (j x) = 0 := by
  let := Fintype.ofFinite N
  have h := congrArg w.v (congrArg j (FiniteField.pow_card x))
  rw [map_pow,w.pow] at h
  have hn : (1 : ℚ) < Fintype.card N := by exact_mod_cast Fintype.one_lt_card
  exact (mul_eq_zero.mp (show ((Fintype.card N : ℚ) - 1) * w.v (j x) = 0 by
    rw [sub_mul,one_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr hn.ne')

attribute [local instance] Laurent.constants Laurent.finite_constants Laurent.constants_galois

theorem constant_trace (R N : Type) [Field R] [Field N] [Algebra R N]
    [Finite N] [FiniteDimensional R N] [IsGalois R N] :
    TraceBound R⸨X⸩ (order R N⸨X⸩) 0 := by
  let w := order R N⸨X⸩
  let j : N →+* N⸨X⸩ := HahnSeries.C
  have hs (g : Gal(N⸨X⸩/R⸨X⸩)) :
      ∃ a : N⸨X⸩, w.AtLeast 0 a ∧ (g ≠ 1 → a ≠ g a) ∧ w.v (a - g a) = 0 := by
    obtain ⟨u,rfl⟩ := (Laurent.liftEquiv R N).surjective g
    obtain ⟨x,hx⟩ : ∃ x : N, u ≠ 1 → x ≠ u x := by
      by_cases hu : u = 1
      · exact ⟨0, fun hn => False.elim (hn hu)⟩
      by_contra! h
      exact hu (AlgEquiv.ext fun x => (h x).2.symm)
    have he : Laurent.liftEquiv R N u (j x) = j (u x) := Laurent.lift_single R N u 0 x
    refine ⟨j x, Or.inr (constant_order w j x).ge, ?_, ?_⟩
    · intro hn
      rw [he]
      exact j.injective.ne (hx (fun h => hn (by rw [h,map_one])))
    · rw [he,← map_sub,constant_order]
  choose a ha hb hc using hs
  refine trace_bound_of_separators a ha (fun g => aut_bound R N⸨X⸩ g (ha g)) hb ?_
  exact le_of_eq ((Finset.sum_congr rfl fun g _ => hc g).trans (Finset.sum_const_zero))

abbrev Cyclic (r : ℕ) := Multiplicative (ZMod (2^r))

theorem cyclic_card (r : ℕ) : Nat.card (Cyclic r) = 2^r := by
  rw [Nat.card_eq_fintype_card,Fintype.card_multiplicative,ZMod.card]

theorem cyclic_two (r : ℕ) : IsPGroup 2 (Cyclic r) := IsPGroup.of_card (cyclic_card r)

theorem large (N : ℕ) : 2*N < 2^(N+1) := by
  rw [pow_succ,mul_comm 2 N]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self) (by decide)

/-- Use exponent zero for a split point, and any sufficiently large exponent
for an auxiliary point. -/
abbrev unramified (R : Type) [Field R] [CharP R 2] [Finite R] (r : ℕ) : Model R :=
  letI := Fintype.ofFinite R
  { E := (Laurent.Const 2 R (2^r))⸨X⸩
    P := Cyclic r
    σ := Laurent.unramified 2 R (2^r)
    b := 0
    trace := constant_trace R (Laurent.Const 2 R (2^r)) }

end
end UnitDistance.Ihara.Sites
