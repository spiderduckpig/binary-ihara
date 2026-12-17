module

public import UnitDistance.BinaryTower.IntegralSplitting
public import UnitDistance.BinaryTower.MovedUpper
public import UnitDistance.BinaryTower.RealOrbit

@[expose] public section

/-! Realize a bounded local quotient over any characteristic-zero
local field with a compatible map of the base parameters modulo the
eighth power. No extension of the input map to the fields is assumed. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
set_option autoImplicit false
set_option maxHeartbeats 1970000
noncomputable section

open Polynomial ValuationTheory.DiscreteValuationField ValuedExtension
open LocalFieldTheory RamificationTheory.HilbertRamification.Higher
open LocalFieldTheory.DiscreteValuationField.ValuedExtension
open scoped Classical ValuativeRel

variable {K E : Type} [Field K] [Field E] [Algebra K E]
    (B : CompleteDVF.{0,0} K) (T : CompleteDVF.{0,0} E)
    [B.valuation.HasExtension T.valuation]
    [FiniteDimensional K E] [IsGalois K E]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      B.toDVF T.toDVF)
    (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]

local instance : Fintype Gal(E/K) := Fintype.ofFinite _
local notation "A₀" => B.valuationSubring
local notation "O₀" => T.valuationSubring
local notation "g₀" => valuationSubringAutOfUniqueExtension h
local notation "U₀" => upperRamificationGroupOfUniqueExtension h
local notation "D" => localCompleteDVF L
local notation "A₁" => CompleteDVF.valuationSubring D
local notation "ι₁" => algebraMap A₁ L

variable {z : ℝ}

theorem transfer_split (N : Type) [Field N] [Algebra L N]
    [FiniteDimensional L N] [IsGalois L N]
    (hb : Nat.card B.residueField = 64) (hd : Nat.card (CompleteDVF.residueField D) = 64)
    (hz : 0 ≤ z) (hz' : z < 2) (hc : ∀ t, z < t → U₀ t = ⊥)
    {t : A₀} (hi : Irreducible t) (M : Model A₀ O₀ g₀ t)
    {π : A₁} (hp : Irreducible π) {f : A₀ →+* CutRing A₁ 8} (ht : f t = red 8 π)
    {p : Polynomial A₁} (hm : p.Monic) (hn : 0 < p.natDegree)
    (he : p.map (red 8) = M.p.map f)
    [IsSplittingField L N (p.map ι₁)] :
    Realized L Gal(E/K) z := by
  let : FiniteDimensional B.residueField T.residueField := residue_fin B T
  let : Finite B.residueField := Nat.finite_of_card_ne_zero (by rw [hb]; decide)
  let : Finite (CompleteDVF.residueField D) := Nat.finite_of_card_ne_zero (by rw [hd]; decide)
  let W := chosenLocalExtensionCompleteDVF L N
  let : FiniteDimensional (CompleteDVF.residueField D) W.residueField := residue_fin D W
  let k : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      (CompleteDVF.toDVF D) W.toDVF :=
    chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension L N
  let v := valuationSubringAutOfUniqueExtension k
  have hv (g : Gal(N/L)) (a : A₁) :
      v g (algebraMap A₁ W.valuationSubring a) = algebraMap A₁ W.valuationSubring a :=
    Subtype.ext (g.commutes (a:L))
  have hπ := addVal_integerMap_eq_ramificationIndex_of_irreducible D W hp
  obtain ⟨b,hb'⟩ := lift_exists L N hm hn
  obtain ⟨φ,hφ,j,hj,ha⟩ := M.transport hp ht he (index_pos D W) hπ v
    (fun _ _ _ => rfl) hv (lift_faithful L N hm) hb'
  have htime : MapsTime φ (ramificationIndex B.toDVF T.toDVF)
      (ramificationIndex (CompleteDVF.toDVF D) W.toDVF) :=
    ⟨_,_,addVal_integerMap_eq_ramificationIndex_of_irreducible B T hi,hπ,hφ⟩
  exact ⟨N,inferInstance,inferInstance,inferInstance,inferInstance,j,
    moved_upper B T D W h k hb hd hz hz' hc htime hj ha⟩

theorem transfer_field [CharZero L] (hb : Nat.card B.residueField = 64)
    (hd : Nat.card (CompleteDVF.residueField D) = 64)
    (hz : 0 ≤ z) (hz' : z < 2) (hc : ∀ t, z < t → U₀ t = ⊥)
    {t : A₀} (hi : Irreducible t) {π : A₁} (hp : Irreducible π)
    {f : A₀ →+* CutRing A₁ 8} (ht : f t = red 8 π) :
    Realized L Gal(E/K) z := by
  let : FiniteDimensional B.residueField T.residueField := residue_fin B T
  let : Finite B.residueField := Nat.finite_of_card_ne_zero (by rw [hb]; decide)
  obtain ⟨M⟩ := real_orbit h (fun r hr => hc r (hz'.trans hr)) hi
  obtain ⟨p,hm,hn,he⟩ := M.choose_lift f
  let N := (p.map ι₁).SplittingField
  let : IsGalois L N := IsGalois.mk
  exact transfer_split B T h L N hb hd hz hz' hc hi M hp ht hm hn he

end
end UnitDistance.BinaryTower.Ramification.Compare
