module

public import UnitDistance.BinaryTower.TransportStable

@[expose] public section

/-! Simultaneous comparison for the direct dyadic construction.
Both applications have d equal to four or five. A finite test field
containing the desired square roots can be chosen independently
of the bounded equal-characteristic Galois quotient. -/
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

open ValuationTheory.DiscreteValuationField.ValuedExtension
open LocalFieldTheory.DiscreteValuationField.ValuedExtension
open IsDiscreteValuationRing IsLocalRing
open UnitDistance.BinaryTower.Ramification.Local
open Slope Slope.Coordinates

section
variable (F C : Type) [Field F] [Field C] [Algebra F C]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel C] [TopologicalSpace C] [IsNonarchimedeanLocalField C]
    [FiniteDimensional F C] [IsGalois F C]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation C)]

theorem unramified_pair {q : ℕ} (hq : 1 < q)
    (hf : Nat.card (localCompleteDVF F).residueField = q)
    (hc : Nat.card (localCompleteDVF C).residueField = q^2)
    (hd : Module.finrank F C = 2) (hu : Irreducible (2:(localCompleteDVF F).valuationSubring)) :
    Irreducible (2:(localCompleteDVF C).valuationSubring) ∧
    localUpperRamificationGroup F C 0 = ⊥ := by
  let V := localCompleteDVF F
  let W := localCompleteDVF C
  let : V.valuation.HasExtension W.valuation := localCompleteDVFValuation_hasExtension F C
  let : Finite V.residueField := Nat.finite_of_card_ne_zero (by rw [hf]; omega)
  let : Finite W.residueField := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ (by omega))
  have hh := (residue_size V W hq hf).symm.trans hc
  have hdeg : residueDegree V.toDVF W.toDVF = 2 :=
    le_antisymm ((Nat.pow_le_pow_iff_right hq).mp hh.le)
      ((Nat.pow_le_pow_iff_right hq).mp hh.ge)
  have hi : ramificationIndex V.toDVF W.toDVF = 1 := by
    have h := degree_formula V W
    rw [hd,hdeg] at h
    omega
  constructor
  · apply order_one
    have he := addVal_integerMap_eq_ramificationIndex_of_irreducible V W hu
    change addVal W.valuationSubring (algebraMap V.valuationSubring W.valuationSubring 2) = _ at he
    rwa [map_ofNat,hi,Nat.cast_one] at he
  let huq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      V.toDVF W.toDVF := by
    intro Γ _ w hw
    exact hasUniqueValuationExtension_of_finite_separable V W w
  have hv := chosenLocalExtensionCompleteDVF_hasUniqueValuationExtension F C W.valuation
  rw [local_upper_zero]
  have he : localLowerRamificationGroup F C 0 = lowerRamificationGroup huq 0 :=
    lowerRamificationGroup_eq_of_valuationSubring_eq
      (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension F C) huq
      ((Valuation.isEquiv_iff_valuationSubring _ _).mp hv) 0
  rw [he]
  exact (Subgroup.card_eq_one.mp ((index_inertia V W huq).symm.trans hi))

end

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

theorem direct {d : ℕ} (hd : 2 ≤ d) (hk : Fintype.card k = 2^d)
    (hB : Fintype.card B = (Fintype.card k)^2) (hdeg : Module.finrank F C = 2)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z < 2)
    (hc : ∀ s : ℝ, z < s → upperRamificationGroupOfUniqueExtension h s = ⊥)
    (hF : Nat.card (localCompleteDVF F).residueField = Fintype.card k)
    (hC : Nat.card (ResidueField A) = Fintype.card B)
    (h2 : Irreducible (2:(localCompleteDVF F).valuationSubring))
    (c : B →+* S) {Y : E} (hY : (t₀:E) * (Y^(2^(2*d)) + Y) = 1)
    {u a : X → A} {r : X → D}
    (hunit : ∀ x, IsUnit (u x)) (ha : ∀ x, u x ^86955 = 1 + 2*a x)
    (hr : ∀ x, r x ^2 = algebraMap C D (u x:C)) :
    ∃ α : P → B, (∀ g : P, g Y = Y + (c (α g):E)) ∧
      Relative k T F C D r a (2*d) c α z := by
  obtain ⟨hu,h0⟩ := unramified_pair F C Fintype.one_lt_card hF (hC.trans hB) hdeg h2
  have hB' : Fintype.card B = 2^(2*d) := by rw [hB,hk,← pow_mul,Nat.mul_comm d]
  obtain ⟨α,hα,hm⟩ := comparison k T h F C D (by omega : 3 ≤ 2*d) hB'
    hz hz' hc hF hC h2 hu h0 c hY hunit ha hr
  exact ⟨α,hα,restrict_marks k T h F C D hk hB hdeg h0 hz hm⟩

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
