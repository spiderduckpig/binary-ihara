module

public import UnitDistance.BinaryTower.TransportRoots
public import UnitDistance.BinaryTower.TransportField
public import UnitDistance.BinaryTower.ShortSeries
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

/-! Transfer over a given eighth root of two with the residue isomorphism
prescribed in advance. The auxiliary root is removed along with the
two original roots in the last theorem. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section


open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
open LocalFieldTheory RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField
open UnitDistance.BinaryTower.Ramification.Local
open Slope Slope.Coordinates

variable (B : Type) [Field B] [Fintype B]

theorem section_with_residue {A : Type} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Finite (ResidueField A)]
    (e : B ≃+* ResidueField A) {π : A} (hπ : Irreducible π) (hπ8 : π^8 = 2) :
    ∃ f : (laurentBase B).valuationSubring →+* CutRing A 8,
      f (seriesRing B PowerSeries.X) = red 8 π ∧
      ∀ a : B, ∃ b : A, f (seriesRing B (PowerSeries.C a)) = red 8 b ∧ residue A b = e a := by
  have hm : π ∈ IsLocalRing.maximalIdeal A := by
    rw [hπ.maximalIdeal_eq,Ideal.mem_span_singleton]
  have htwo : (2:A) ∈ (IsLocalRing.maximalIdeal A)^8 := by
    rw [← hπ8]
    exact Ideal.pow_mem_pow hm 8
  have hx : (red 8 π)^8 = 0 := by
    rw [← map_pow,red_eq_zero]
    exact Ideal.pow_mem_pow hm 8
  obtain ⟨g⟩ := coeff_section htwo
  let r := (toResidue (R:=A) (show 1 ≤ 8 by decide)).comp g
  let u := RingEquiv.ofBijective r ⟨r.injective,Finite.surjective_of_injective r.injective⟩
  let s := g.comp (u.symm.toRingHom.comp e.toRingHom)
  refine ⟨(shortSeries s _ hx).comp (seriesRing B).symm.toRingHom, by simp, ?_⟩
  intro a
  obtain ⟨b,hb⟩ := red_surj 8 (s a)
  refine ⟨b,?_,?_⟩
  · change shortSeries s _ hx ((seriesRing B).symm (seriesRing B (PowerSeries.C a))) = _
    rw [RingEquiv.symm_apply_apply,hb]
    change Polynomial.eval₂RingHom s _ (PowerSeries.trunc 8 (PowerSeries.C a)) = _
    rw [PowerSeries.trunc_C 7]
    exact Polynomial.eval₂_C _ _
  · change toResidue (R:=A) (show 1 ≤ 8 by decide) (red 8 b) = _
    rw [hb]
    exact u.apply_symm_apply (e a)

variable {E : Type} [Field E] [Algebra (Laurent B) E]
    [FiniteDimensional (Laurent B) E] [IsGalois (Laurent B) E]
    {z : ℝ} (hz : 0 ≤ z) (hz' : z < 2)
    (T : CompleteDVF.{0,0} E) [(laurentBase B).valuation.HasExtension T.valuation]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      (laurentBase B).toDVF T.toDVF)
    (hc : ∀ s : ℝ, z < s → upperRamificationGroupOfUniqueExtension h s = ⊥)

include hz hz' hc in
theorem with_digits (L : Type) [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    (e : B ≃+* (localCompleteDVF L).residueField)
    {π : (localCompleteDVF L).valuationSubring} (hp : Irreducible π) (hp8 : π^8 = 2) :
    ∃ f : (laurentBase B).valuationSubring →+* CutRing (localCompleteDVF L).valuationSubring 8,
      (∀ a : B, ∃ b, f (seriesRing B (PowerSeries.C a)) = red 8 b ∧
        residue _ b = e a) ∧
      Compared (laurentBase B) T h L z (seriesRing B PowerSeries.X) π f := by
  let D := localCompleteDVF L
  have hd : Nat.card D.residueField = Fintype.card B := by
    rw [Nat.card_congr e.symm.toEquiv,Nat.card_eq_fintype_card]
  let : Finite D.residueField := Nat.finite_of_card_ne_zero (by rw [hd]; exact Fintype.card_ne_zero)
  obtain ⟨f,hf,ha⟩ := section_with_residue B e hp hp8
  have hb : Nat.card (laurentBase B).residueField = Fintype.card B := by
    rw [Nat.card_congr (residueEquiv B).toEquiv,Nat.card_eq_fintype_card]
  exact ⟨f,ha,transfer_field (laurentBase B) T h L Fintype.one_lt_card hb hd hz hz' hc
    (parameter_irreducible B) hp hf⟩

include hz hz' hc in
theorem dyadic : AtRoot (Fintype.card B) Gal(E/Laurent B) z 1 := by
  apply from_eight _ _ _ hz hz'
  intro L _ _ _ _ _ hd π hp hp8
  let D := localCompleteDVF L
  let : Finite D.residueField := Nat.finite_of_card_ne_zero (by rw [hd]; exact Fintype.card_ne_zero)
  let : Fintype D.residueField := Fintype.ofFinite _
  let e : B ≃+* D.residueField := FiniteField.ringEquivOfCardEq
    (by rw [← Nat.card_eq_fintype_card (α := D.residueField),hd])
  obtain ⟨_,_,hx⟩ := with_digits B hz hz' T h hc L e hp hp8
  exact realize (laurentBase B) T h L hx


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
