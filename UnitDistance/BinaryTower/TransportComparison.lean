module

public import UnitDistance.BinaryTower.TransportDyadic
public import UnitDistance.BinaryTower.TransportResult

@[expose] public section

/-! Mixed-characteristic comparison for the fixed dyads.
The Laurent base has the smaller constant field k. The larger
unramified coefficient field B need only occur in the extension.
The common residue identification and the change by an eighth
power are independent of the unit and of the inertia element. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section


open UnitDistance.MixedTower.Local
open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField
open scoped ValuativeRel
open Finset
open ValuationTheory.DiscreteValuationField

open IsLocalRing
open UnitDistance.BinaryTower.Ramification.Local
open Slope Slope.Coordinates

variable (k : Type) [Field k] [Fintype k] {E B X : Type} [Field E]
    [Algebra (Laurent k) E] [FiniteDimensional (Laurent k) E] [IsGalois (Laurent k) E]
    [Field B] [Fintype B] [CharP B 2]
    (T : CompleteDVF.{0,0} E) [(laurentBase k).valuation.HasExtension T.valuation]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      (laurentBase k).toDVF T.toDVF)
local notation "S" => T.valuationSubring
local notation "P" => Gal(E/Laurent k)
local notation "γ" => valuationSubringAutOfUniqueExtension h
local notation "t₀" => algebraMap (CompleteDVF.valuationSubring (laurentBase k)) S
  (seriesRing k PowerSeries.X)

variable (F C D : Type) [Field F] [Field C] [Field D] [Algebra F C] [Algebra C D]
    [Algebra F D] [IsScalarTower F C D]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel C] [TopologicalSpace C] [IsNonarchimedeanLocalField C]
    [FiniteDimensional F C] [FiniteDimensional F D] [IsGalois F C] [CharZero F]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation C)]
local notation "A" => CompleteDVF.valuationSubring (localCompleteDVF C)

theorem comparison {n : ℕ} (hn : 3 ≤ n) (hB : Fintype.card B = 2^n)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z < 2)
    (hc : ∀ s : ℝ, z < s → upperRamificationGroupOfUniqueExtension h s = ⊥)
    (hF : Nat.card (localCompleteDVF F).residueField = Fintype.card k)
    (hC : Nat.card (ResidueField A) = Fintype.card B)
    (h2 : Irreducible (2:(localCompleteDVF F).valuationSubring))
    (hu : Irreducible (2:A)) (h0 : localUpperRamificationGroup F C 0 = ⊥)
    (c : B →+* S) {Y : E} (hY : (t₀:E) * (Y^(2^n) + Y) = 1)
    {u a : X → A} {r : X → D}
    (hunit : ∀ x, IsUnit (u x)) (ha : ∀ x, u x ^86955 = 1 + 2*a x)
    (hr : ∀ x, r x ^2 = algebraMap C D (u x:C)) :
    ∃ α : P → B, (∀ g : P, g Y = Y + (c (α g):E)) ∧
      MarkedUnits T F C D r a n c γ α z := by
  let : CharP E 2 := charP_of_injective_ringHom ((algebraMap S E).comp c).injective 2
  have ht (g : P) : γ g t₀ = t₀ := Subtype.ext (g.commutes (seriesRing k PowerSeries.X : Laurent k))
  have htr (g : P) : ∃ b : B, g Y = Y + (c b:E) :=
    translate T hB c g.toRingEquiv hY (congrArg Subtype.val (ht g))
  choose α hα using htr
  have H : Pole T n t₀ c γ α := ⟨Y,(fun g => g.toRingEquiv),hY,fun _ _ => rfl,ht,hα⟩
  refine ⟨α,hα,finish T F C D hu h0 hunit hr ?_⟩
  apply marked_unramified F (tests D r) (detects T C a n c γ α) z hz hz' h2
  intro K _ _ _ _ _ _ _ _ hcard π hp hp8
  let J := localCompleteDVF K
  have he : Nat.card J.residueField = Fintype.card k := hcard.trans hF
  let : Finite J.residueField := Nat.finite_of_card_ne_zero (by rw [he]; exact Fintype.card_ne_zero)
  let : Fintype J.residueField := Fintype.ofFinite _
  let e : k ≃+* J.residueField := FiniteField.ringEquivOfCardEq
    (by rw [← Nat.card_eq_fintype_card (α := J.residueField),he])
  obtain ⟨_,_,N,hN,hKN,hfin,hgal,f,hf,hb,φ,hφ,_,hg⟩ := with_digits k hz hz' T h hc K e hp hp8
  exact attach T F C D K N hp hp8 hn hB hu hC h0 H hφ hg hf.2 hb hunit ha hr

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
