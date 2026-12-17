module

public import UnitDistance.BinaryTower.InertiaTime
public import UnitDistance.BinaryTower.OrbitVariation
public import UnitDistance.BinaryTower.FractionDepth
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.Valuation.LocalRingEquiv

@[expose] public section

/-! The complete discrete valuation on the concrete Laurent field, with
the specified uniformizer and coefficient field. -/
namespace UnitDistance.BinaryTower.Ramification.Local
open ValuationTheory ValuationTheory.DiscreteValuationField
open PowerSeries IsDiscreteValuationRing Slope Slope.Coordinates Slope.Hasse
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

variable (B : Type) [Field B]

def laurentBase : CompleteDVF.{0,0} (Laurent B) where
  ValueGroup := WithZero (Multiplicative ℤ)
  valuation := (IsDiscreteValuationRing.maximalIdeal (PowerSeries B)).valuation (Laurent B)
  instCompleteDiscrete := by
    let e := equivValuationSubring (A:=PowerSeries B) (K:=Laurent B)
    letI : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries B)) (PowerSeries B) := by
      rw [PowerSeries.maximalIdeal_eq_span_X]
      infer_instance
    refine { isRankOneDiscrete := inferInstance, isAdicComplete := ?_ }
    have he := isAdicComplete_map_ringEquiv (IsLocalRing.maximalIdeal (PowerSeries B)) e
    rw [← ringEquiv_map_maximalIdeal e]
    exact he

def seriesRing : PowerSeries B ≃+* (laurentBase B).valuationSubring :=
  equivValuationSubring (A:=PowerSeries B) (K:=Laurent B)

theorem seriesRing_val (f : PowerSeries B) : (seriesRing B f).val = incl B f := rfl

def residueEquiv : (laurentBase B).residueField ≃+* B :=
  (IsLocalRing.ResidueField.mapEquiv (seriesRing B)).symm.trans PowerSeries.residueFieldOfPowerSeries

theorem parameter_irreducible : Irreducible (seriesRing B X) :=
  X_irreducible.map (seriesRing B)

variable {B} {E : Type} [Field E] [Algebra (Laurent B) E] {target : DVF.{0,0} E}
    [(laurentBase B).valuation.HasExtension target.valuation]
    [FiniteDimensional (Laurent B) E] [IsGalois (Laurent B) E]
    [Algebra.IsSeparable (laurentBase B).residueField target.residueField]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      (laurentBase B).toDVF target)

open RamificationTheory.HilbertRamification.Higher
local notation "O" => target.valuationSubring
local notation "A" => CompleteDVF.valuationSubring (laurentBase B)

def localDepth (target : DVF.{0,0} E) : Depth E :=
  letI := target.valuationSubring_isFractionRing
  Depth.normalized target.valuationSubring E

omit [FiniteDimensional (Laurent B) E] [IsGalois (Laurent B) E]
    [(laurentBase B).valuation.HasExtension target.valuation]
    [Algebra.IsSeparable (laurentBase B).residueField target.residueField] in
theorem local_at {z : O} (hz : z ≠ 0) :
    (localDepth target).At (Depth.ord O z) (z : E) := by
  letI := target.valuationSubring_isFractionRing
  exact ⟨fun he => hz (Subtype.ext he), Depth.fraction_map O E hz⟩

omit [FiniteDimensional (Laurent B) E] [IsGalois (Laurent B) E]
    [(laurentBase B).valuation.HasExtension target.valuation]
    [Algebra.IsSeparable (laurentBase B).residueField target.residueField] in
theorem local_nonneg (z : O) : (localDepth target).Over 0 (z : E) := by
  by_cases hz : z = 0
  · rw [hz]; exact (localDepth target).zero _
  exact (local_at hz).over.weaken (Int.natCast_nonneg _)

theorem depths :
    BaseDepth B (localDepth target) (Nat.card (lowerRamificationGroup h 0)) := by
  constructor
  · exact_mod_cast Nat.card_pos (α:=lowerRamificationGroup h 0)
  · let t := algebraMap A O (seriesRing B X)
    have hh : addVal O t = (Nat.card (lowerRamificationGroup h 0) : ℕ∞) :=
      time_order h (parameter_irreducible B)
    have ht : t ≠ 0 := by
      intro ht; rw [ht,addVal_zero] at hh; exact ENat.coe_ne_top _ hh.symm
    have hu := local_at (target:=target) ht
    rw [Depth.ord,hh,ENat.toNat_coe] at hu
    exact hu
  · intro f
    exact local_nonneg (target:=target) (algebraMap A O (seriesRing B f))

end
end UnitDistance.BinaryTower.Ramification.Local
