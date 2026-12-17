module

public import Ihara.OrderIntegral
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section

/-!
# A least positive order and a finite residue field

The discreteness argument uses the explicit denominator for the order.
Finiteness of the residue field follows from finiteness of the integral
closure as a module over the power series ring.
-/

namespace Ihara.Ram
noncomputable section
set_option autoImplicit false
open Module LaurentSeries PowerSeries IsLocalRing

variable (k L : Type) [Field k] [Field L] [Algebra k⸨X⸩ L] [FiniteDimensional k⸨X⸩ L]
    [IsGalois k⸨X⸩ L]

theorem least_order : ∃ π : L, 0 < (order k L).v π ∧
    ∀ x, 0 < (order k L).v x → (order k L).v π ≤ (order k L).v x := by
  classical
  let w := order k L
  let n : ℚ := finrank k⸨X⸩ L
  have hn : 0 < n := by unfold n; exact_mod_cast finrank_pos
  let P (m : ℕ) := ∃ x, 0 < w.v x ∧ w.v x = (m:ℚ) / n
  have hx (x : L) (h : 0 < w.v x) : ∃ m : ℕ, P m ∧ w.v x = (m:ℚ) / n := by
    let a := (Algebra.norm k⸨X⸩ x).order
    have he : w.v x = (a:ℚ) / n := rfl
    have ha : 0 ≤ a := by
      have hh : (0:ℚ) < a := by
        apply (lt_div_iff₀ hn).mp at h
        simpa using h
      exact_mod_cast hh.le
    have hm : w.v x = (a.natAbs:ℚ) / n := by
      rw [he,← Int.cast_natCast,Int.natAbs_of_nonneg ha]
    exact ⟨a.natAbs,⟨x,h,hm⟩,hm⟩
  have hP : ∃ m, P m := by
    have ht : 0 < w.v (algebraMap k⸨X⸩ L (HahnSeries.single 1 1)) := by
      rw [show w = order k L from rfl,order_base,HahnSeries.order_single one_ne_zero]
      norm_num
    obtain ⟨m,hm,_⟩ := hx _ ht
    exact ⟨m,hm⟩
  obtain ⟨π,hπ,he⟩ := Nat.find_spec hP
  refine ⟨π,hπ,fun x h => ?_⟩
  obtain ⟨m,hp,h'⟩ := hx _ h
  change w.v π ≤ w.v x
  rw [he,h']
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.find_min' hP hp)) hn.le

variable [Algebra k⟦X⟧ L] [IsScalarTower k⟦X⟧ k⸨X⸩ L]

abbrev Whole (k L : Type) [Field k] [Field L] [Algebra k⟦X⟧ L] := integralClosure k⟦X⟧ L

theorem whole_order (x : Whole k L) : 0 ≤ (order k L).v x.val :=
  (order k L).atLeast_zero.mp (order_of_integral k L x.property)

theorem whole_unit (x : Whole k L) : IsUnit x ↔ x.val ≠ 0 ∧ (order k L).v x.val = 0 := by
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
    have he : x.val * y.val = 1 := congrArg Subtype.val hy
    have h₁ := left_ne_zero_of_mul_eq_one he
    have h₂ := right_ne_zero_of_mul_eq_one he
    refine ⟨h₁,?_⟩
    have hh := (order k L).mul h₁ h₂
    rw [he,OrderFn.one] at hh
    linarith [whole_order k L x,whole_order k L y]
  · rintro ⟨hx,hv⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨x.val⁻¹,integral_of_order k L ?_⟩,
      Subtype.ext (mul_inv_cancel₀ hx)⟩
    exact Or.inr (by rw [OrderFn.inv,hv,neg_zero])

theorem whole_nonunit (x : Whole k L) :
    ¬IsUnit x ↔ x.val = 0 ∨ 0 < (order k L).v x.val := by
  rw [whole_unit]
  have h := whole_order k L x
  by_cases he : x.val = 0
  · simp [he]
  simp only [he,ne_eq,not_false_eq_true,true_and,false_or]
  exact ne_comm.trans (lt_iff_le_and_ne.trans (and_iff_right h)).symm

theorem whole_local : IsLocalRing (Whole k L) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  by_cases ha : IsUnit a
  · exact Or.inl ha
  right
  apply (whole_unit k L _).mpr
  rcases (whole_nonunit k L a).mp ha with h|h
  · change (1:L) - a.val ≠ 0 ∧ (order k L).v (1 - a.val) = 0
    simp [h]
  have hh := ((order k L).exact_bound a.val).neg.dominant (x := 1) one_ne_zero
    (by rw [OrderFn.one]; exact h)
  rw [OrderFn.one,← sub_eq_add_neg] at hh
  exact hh

attribute [local instance] whole_local

theorem whole_residue_finite [Finite k] : Finite (ResidueField (Whole k L)) := by
  let _ : Module.Finite k⟦X⟧ (Whole k L) :=
    IsIntegralClosure.finite k⟦X⟧ k⸨X⸩ L _
  let _ : FaithfulSMul k⟦X⟧ (Whole k L) := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    apply Function.Injective.of_comp (f := algebraMap (Whole k L) L)
    rw [← RingHom.coe_comp,← IsScalarTower.algebraMap_eq k⟦X⟧ (Whole k L) L,
      IsScalarTower.algebraMap_eq k⟦X⟧ k⸨X⸩ L]
    exact (algebraMap k⸨X⸩ L).injective.comp (IsFractionRing.injective _ _)
  exact ResidueField.finite_of_finite (R := k⟦X⟧)
    (Finite.of_equiv k residueFieldOfPowerSeries.symm.toEquiv)

end
end Ihara.Ram
