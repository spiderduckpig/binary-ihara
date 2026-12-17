module

public import UnitDistance.BinaryTower.FieldMove
public import UnitDistance.BinaryTower.ShortSeries
public import UnitDistance.BinaryTower.RamifiedImage
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

/-! Every finite Galois quotient of B((t)) bounded strictly below
upper index two is realized with the same bound over every dyadic
local field with residue field of order 64. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section

open LocalFieldTheory RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField
open UnitDistance.BinaryTower.Ramification.Local
open Slope Slope.Coordinates Slope.Coordinates.Place

variable (B : Type) [Field B] [Fintype B]
    {E : Type} [Field E] [Algebra (Laurent B) E]
    [FiniteDimensional (Laurent B) E] [IsGalois (Laurent B) E]

theorem dyadic (hB : Fintype.card B = 64) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 2)
    (T : CompleteDVF.{0,0} E) [(laurentBase B).valuation.HasExtension T.valuation]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      (laurentBase B).toDVF T.toDVF)
    (hc : ∀ s : ℝ, z < s → upperRamificationGroupOfUniqueExtension h s = ⊥) :
    AtDepth Gal(E/Laurent B) z 1 := by
  apply from_eight _ _ hz hz'
  intro L _ _ _ _ _ hd
  let D := localCompleteDVF L
  let A := D.valuationSubring
  have hcard : Nat.card (ResidueField A) = 64 := hd.1
  let : Finite (ResidueField A) := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  let : Fintype (ResidueField A) := Fintype.ofFinite _
  let e : B ≃+* ResidueField A := FiniteField.ringEquivOfCardEq
    (by rw [hB,← Nat.card_eq_fintype_card,hcard])
  obtain ⟨π,hπ⟩ := exists_irreducible A
  obtain ⟨f,hf⟩ := base_section hd.2 hπ
  let F := (f.comp (seriesRing (ResidueField A)).toRingHom).comp
    ((PowerSeries.map e.toRingHom).comp (seriesRing B).symm.toRingHom)
  have ht : F (seriesRing B PowerSeries.X) = red 8 π := by
    simpa [F] using hf
  have hb : Nat.card (laurentBase B).residueField = 64 := by
    rw [Nat.card_congr (residueEquiv B).toEquiv,Nat.card_eq_fintype_card,hB]
  exact transfer_field (laurentBase B) T h L hb hd.1 hz hz' hc
    (parameter_irreducible B) hπ ht

theorem of_limited (hB : Fintype.card B = 64) (Z : Cut) (hz : (Z.a:ℝ)/Z.b < 2)
    (h : Limited (laurentBase B) (E:=E) Z) :
    AtDepth Gal(E/Laurent B) ((Z.a:ℝ)/Z.b) 1 := by
  obtain ⟨T,_,hu,hc⟩ := h
  exact dyadic B hB (by positivity) hz T hu hc

end
end UnitDistance.BinaryTower.Ramification.Compare
