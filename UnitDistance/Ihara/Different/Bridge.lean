module

public import UnitDistance.Ihara.Different.Order
public import UnitDistance.BinaryTower.RamifiedImage
public import Ihara.TraceBound

@[expose] public section

/-! # From a last upper break to the trace bound

A single integral generator separates the Galois automorphisms. For
each automorphism its displacement has base-normalized order equal
to its intrinsic ramification number divided by the inertia order.
The sum is bounded by the Herbrand formula at the specified cutoff.
-/

namespace UnitDistance.Ihara.Different
open _root_.Ihara.Ram LaurentSeries
open BinaryTower BinaryTower.Slope.Coordinates BinaryTower.Ramification.Local
open RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField ValuedExtension MixedTower.Local
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

attribute [local instance] algebra finite galois

section Hilbert

variable {R E : Type} [Field R] [Field E] [Algebra (Laurent R) E]
    {target : DVF.{0,0} E} [(laurentBase R).valuation.HasExtension target.valuation]
    [FiniteDimensional (Laurent R) E] [IsGalois (Laurent R) E]
    [Algebra.IsSeparable (laurentBase R).residueField target.residueField]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      (laurentBase R).toDVF target)

local notation "I₀" => lowerRamificationGroup h 0
local notation "a₀" => chosenRamificationGeneratorOfUniqueExtension h
local notation "g₀" => valuationSubringAutOfUniqueExtension h

/-- The cost of integral trace tests is at most the normalized Hilbert sum. -/
theorem traceBound_hilbert :
    TraceBound R⸨X⸩ (order R E) ((hilbertSum h : ℚ) / Nat.card I₀) := by
  classical
  refine trace_bound_of_separators (fun _ : Gal(E/R⸨X⸩) => (a₀ : E))
    (fun _ => Or.inr (order_nonneg h a₀)) ?_ ?_ ?_
  · exact fun g => Or.inr (order_nonneg h (g₀ (gal R E g) a₀))
  · intro g hg he
    apply hg
    apply (gal R E).injective
    rw [map_one]
    exact values_injective h he.symm
  · apply le_of_eq
    unfold hilbertSum
    rw [Nat.cast_sum, Finset.sum_div]
    let : Fintype Gal(E/Laurent R) := Fintype.ofFinite _
    apply Fintype.sum_equiv (gal R E).toEquiv
    intro g
    rw [OrderFn.sub_swap]
    exact order_eq_addVal h (g₀ (gal R E g) a₀ - a₀)

/-- Keep the contribution of the identity in Herbrand's sum. Since each
positive upper group is a subgroup of inertia, the inverse Herbrand
function dominates the identity. This gives zero cost when inertia is trivial. -/
theorem hilbert_le_index_sub_one {z : ℚ} (hz : 0 ≤ z)
    (hc : ∀ t : ℝ, (z : ℝ) < t → upperRamificationGroupOfUniqueExtension h t = ⊥) :
    (hilbertSum h : ℚ) ≤ (Nat.card I₀ - 1 : ℚ) * (1 + z) := by
  have hzr : (0 : ℝ) ≤ z := by exact_mod_cast hz
  have he : (0 : ℝ) < Nat.card I₀ := by exact_mod_cast Nat.card_pos (α := I₀)
  have hi : ∀ t > (0 : ℝ), Nat.card (upperRamificationGroupOfUniqueExtension h t) ≤
      Nat.card I₀ := by
    intro t ht
    exact Nat.card_le_card_of_injective _
      (Subgroup.inclusion_injective (lowerRamificationGroup_antitone h (psi_nonneg h ht.le)))
  have hs := psi_increment h (le_refl 0) hzr hi
  rw [psi_zero, sub_zero, sub_zero] at hs
  have hp := le_of_mul_le_mul_left hs he
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  linarith only [hp, hilbertSum_of_after_bot h hzr hc]

theorem normalizedHilbert_lt {z : ℚ} (hz : 0 ≤ z)
    (hc : ∀ t : ℝ, (z : ℝ) < t → upperRamificationGroupOfUniqueExtension h t = ⊥) :
    (hilbertSum h : ℚ) / Nat.card I₀ < 1 + z := by
  have he : (0 : ℚ) < Nat.card I₀ := by exact_mod_cast Nat.card_pos (α := I₀)
  rw [div_lt_iff₀ he, mul_comm]
  exact (hilbert_le_index_sub_one h hz hc).trans_lt
    (mul_lt_mul_of_pos_right (sub_lt_self _ zero_lt_one) (by positivity))

/-- The finite-index version of the trace bound. -/
theorem traceBound_index {z : ℚ} (hz : 0 ≤ z)
    (hc : ∀ t : ℝ, (z : ℝ) < t → upperRamificationGroupOfUniqueExtension h t = ⊥) :
    TraceBound R⸨X⸩ (order R E) (((Nat.card I₀ : ℚ) - 1) * (1 + z) / Nat.card I₀) :=
  (traceBound_hilbert h).enlarge
    (div_le_div_of_nonneg_right (hilbert_le_index_sub_one h hz hc) (Nat.cast_nonneg _))

theorem traceBound_of_upper {z : ℚ} (hz : 0 ≤ z)
    (hc : ∀ t : ℝ, (z : ℝ) < t → upperRamificationGroupOfUniqueExtension h t = ⊥) :
    TraceBound R⸨X⸩ (order R E) (1 + z) :=
  (traceBound_hilbert h).enlarge (normalizedHilbert_lt h hz hc).le

end Hilbert

variable (R E : Type) [Field R] [Field E] [Algebra (Laurent R) E]
    [FiniteDimensional (Laurent R) E] [IsGalois (Laurent R) E]

/-- The different and ramification index of one prolongation of the
Laurent series valuation, together with the cost of its trace tests. -/
structure Estimate (z : ℚ) where
  T : CompleteDVF.{0,0} E
  [extendsBase : (laurentBase R).valuation.HasExtension T.valuation]
  [torsionFree : Module.IsTorsionFree (laurentBase R).valuationSubring T.valuationSubring]
  d : ℕ
  e : ℕ
  different : differentIdeal (laurentBase R).valuationSubring T.valuationSubring =
    T.maximalIdeal ^ d
  index : IsDiscreteValuationRing.addVal T.valuationSubring
    (algebraMap (laurentBase R).valuationSubring T.valuationSubring
      (seriesRing R PowerSeries.X)) = (e : ℕ∞)
  pos : 0 < e
  le_degree : e ≤ Module.finrank (Laurent R) E
  bound : (d : ℚ) ≤ ((e : ℚ) - 1) * (1 + z)
  strict : (d : ℚ) / e < 1 + z
  trace : TraceBound R⸨X⸩ (order R E) ((d : ℚ) / e)

/-- Turn an upper bound at any nonnegative rational cut into a simultaneous
estimate of the local different, index and trace tests. -/
theorem estimate_of_upper [Finite R] {z : ℚ} (hz : 0 ≤ z)
    (T : CompleteDVF.{0,0} E) [hT : (laurentBase R).valuation.HasExtension T.valuation]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      (laurentBase R).toDVF T.toDVF)
    (hc : ∀ t : ℝ, (z : ℝ) < t → upperRamificationGroupOfUniqueExtension h t = ⊥) :
    Nonempty (Estimate R E z) := by
  let b := laurentBase R
  let : IsScalarTower b.valuationSubring T.valuationSubring E :=
    Valuation.valuationSubring_isScalarTower_of_hasExtension b.valuation T.valuation
  let : Module.Finite b.valuationSubring T.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable b T
  let : FiniteDimensional b.residueField T.residueField :=
    residueField_finiteDimensional_of_moduleFinite b T
  let : Finite b.residueField := Finite.of_injective (residueEquiv R) (residueEquiv R).injective
  let tf : Module.IsTorsionFree b.valuationSubring T.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable b T
  exact ⟨{
    T := T
    extendsBase := hT
    torsionFree := tf
    d := hilbertSum h
    e := Nat.card (lowerRamificationGroup h 0)
    different := different_eq_hilbertSum h
    index := time_order h (parameter_irreducible R)
    pos := Nat.card_pos
    le_degree := (lowerRamificationGroup h 0).card_le_card_group.trans
      (IsGalois.card_aut_eq_finrank (Laurent R) E).le
    bound := hilbert_le_index_sub_one h hz hc
    strict := normalizedHilbert_lt h hz hc
    trace := traceBound_hilbert h }⟩

theorem different_and_trace [Finite R] {Z : Cut} (hl : Limited (laurentBase R) (E := E) Z) :
    Nonempty (Estimate R E ((Z.a : ℚ) / Z.b)) := by
  obtain ⟨T, hT, h, hc⟩ := hl
  apply estimate_of_upper R E (by positivity) T h
  simpa only [Rat.cast_div, Rat.cast_natCast] using hc

/-- The correction from the inertia order can always be weakened to a
correction from the degree of the field extension. -/
theorem traceBound_of_estimate {z : ℚ} (hz : 0 ≤ z) (D : Estimate R E z) :
    TraceBound R⸨X⸩ (order R E)
      ((1 - 1 / (Module.finrank (Laurent R) E : ℚ)) * (1 + z)) := by
  have he : (0 : ℚ) < D.e := by exact_mod_cast D.pos
  have hn : (D.e : ℚ) ≤ Module.finrank (Laurent R) E := by exact_mod_cast D.le_degree
  refine D.trace.enlarge ((div_le_div_of_nonneg_right D.bound he.le).trans ?_)
  rw [mul_div_right_comm, sub_div, div_self he.ne']
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (one_div_le_one_div_of_le he hn) 1) (by positivity)

/-- A bound retaining a finite-degree saving without choosing a valuation. -/
theorem traceBound_degree [Finite R] {Z : Cut} (hl : Limited (laurentBase R) (E := E) Z) :
    TraceBound R⸨X⸩ (order R E)
      ((1 - 1 / (Module.finrank (Laurent R) E : ℚ)) * (1 + (Z.a : ℚ) / Z.b)) := by
  obtain ⟨D⟩ := different_and_trace R E hl
  exact traceBound_of_estimate R E (by positivity) D

/-- A local Taylor bound over the fraction field suffices for the Laurent
series trace tests on the same extension field, in any residue degree. -/
theorem traceBound [Finite R] {Z : Cut} (hl : Limited (laurentBase R) (E := E) Z) :
    TraceBound R⸨X⸩ (order R E) (1 + (Z.a : ℚ) / Z.b) := by
  apply (traceBound_degree R E hl).enlarge
  exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))

end
end UnitDistance.Ihara.Different
