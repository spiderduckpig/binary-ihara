module

public import UnitDistance.BinaryTower.RootBreak
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionTopology

@[expose] public section

/-! Reduction of the mixed-characteristic problem to arbitrary high
absolute ramification by successive quadratic extensions. The bound
on the upper filtration is unchanged. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open UnitDistance.MixedTower.Local
open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField
open scoped ValuativeRel
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1320000
noncomputable section

open ValuationTheory.DiscreteValuationField IsDiscreteValuationRing
open Polynomial IntermediateField

variable {K : Type} [Field K]

theorem field_root (p : K[X]) (hp : 0 < p.natDegree) :
    ∃ L : Type, ∃ _field : Field L, ∃ _alg : Algebra K L, ∃ _fin : FiniteDimensional K L,
      ∃ x : L, aeval x p = 0 ∧ Module.finrank K L ≤ p.natDegree := by
  have hne : p ≠ 0 := ne_zero_of_natDegree_gt hp
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) p
    (natDegree_pos_iff_degree_pos.mp hp).ne'
  let L := IntermediateField.adjoin K ({x} : Set (AlgebraicClosure K))
  let y : L := ⟨x,IntermediateField.mem_adjoin_simple_self K x⟩
  have hi := (Algebra.IsAlgebraic.isAlgebraic (R:=K) x).isIntegral
  let : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hi
  refine ⟨L,inferInstance,inferInstance,inferInstance,y,?_,?_⟩
  · apply (show Function.Injective L.toSubalgebra.val from fun _ _ hh => Subtype.ext hh)
    rw [map_zero,← aeval_algHom_apply L.toSubalgebra.val]
    exact hx
  change Module.finrank K (IntermediateField.adjoin K {x}) ≤ _
  rw [IntermediateField.adjoin.finrank hi]
  exact natDegree_le_of_dvd (minpoly.dvd K x hx) hne

theorem square_field (t : K) :
    ∃ L : Type, ∃ _field : Field L, ∃ _alg : Algebra K L, ∃ _fin : FiniteDimensional K L,
      ∃ x : L, x^2 = algebraMap K L t ∧ Module.finrank K L ≤ 2 := by
  have hd : (X^2 - C t).natDegree = 2 := by rw [natDegree_sub_C,natDegree_X_pow]
  obtain ⟨L,hL,ha,hf,x,hx,hl⟩ := field_root (X^2-C t) (by rw [hd]; decide)
  exact ⟨L,hL,ha,hf,x,by simpa only [map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero] using hx,
    hl.trans hd.le⟩

variable (P : Type) [Group P] (z : ℝ)

def AtDepth (k : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K], Deep (localCompleteDVF K) k → Realized K P z

theorem reduce (hz : 0 ≤ z) (hs : z < 2) {k : ℕ} (hk : 0 < k)
    (h : AtDepth P z (2*k)) : AtDepth P z k := by
  intro K _ _ _ _ _ hd
  let B := localCompleteDVF K
  obtain ⟨t,ht⟩ := exists_irreducible B.valuationSubring
  obtain ⟨L,hL,ha,hf,x,hx,hn⟩ := square_field (t:K)
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let : NontriviallyNormedField L := finiteExtensionSpectralNormedField K L
  let : ValuativeRel L := finiteExtensionSpectralValuativeRel K L
  let : IsNonarchimedeanLocalField L := finiteExtensionSpectralIsNonarchimedeanLocalField K L
  let : Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L) :=
    finiteExtensionSpectralValuation_hasExtension K L
  let T := localCompleteDVF L
  let : B.valuation.HasExtension T.valuation := localCompleteDVFValuation_hasExtension K L
  obtain ⟨u,hu⟩ := integral_root B T (t:=t) hx
  obtain ⟨he,hf',hr,_⟩ := quadratic_index B T ht hu hn
  let : Algebra.IsQuadraticExtension K L := {finrank_eq_two' := hr}
  refine descend K L hz hs ?_ (h L (deeper B T hd he hf'))
  let U := chosenLocalExtensionCompleteDVF K L
  let huq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      B.toDVF U.toDVF := chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K L
  exact full_upper B U huq (full_lower B U huq ht hx hn hk hd)

theorem from_eight (hz : 0 ≤ z) (hs : z < 2) (h : AtDepth P z 8) : AtDepth P z 1 :=
  reduce P z hz hs (by decide) (reduce P z hz hs (by decide) (reduce P z hz hs (by decide) h))

end
end UnitDistance.BinaryTower.Ramification.Compare
