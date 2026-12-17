module

public import UnitDistance.BinaryTower.TransportOrder
public import UnitDistance.BinaryTower.TransportOrbit
public import UnitDistance.BinaryTower.FieldMove

@[expose] public section

/-! Transfer a finite Galois quotient and its action on the truncated
ring simultaneously. All scalar values are retained, so the same
comparison works for every unit character in the extension. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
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

/-- Witnesses for the bounded quotient, with a comparison map that
is equivariant and induces the chosen map on the base ring. -/
def Compared (z : ℝ) (t : A₀) (π : A₁) (f : A₀ →+* CutRing A₁ 8) : Prop :=
  ∃ N : Type, ∃ _field : Field N, ∃ _alg : Algebra L N, ∃ _fin : FiniteDimensional L N,
    ∃ _gal : IsGalois L N, ∃ j : Gal(N/L) →* Gal(E/K), Function.Bijective j ∧
      (∀ t : ℝ, z < t → ∀ σ ∈ RamificationTheory.LocalField.localUpperRamificationGroup L N t,
        j σ = 1) ∧
      let W := chosenLocalExtensionCompleteDVF L N
      let k : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
          (CompleteDVF.toDVF D) W.toDVF :=
        chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension L N
      let m := 4 * ramificationIndex (CompleteDVF.toDVF D) W.toDVF
      let ι := algebraMap A₁ W.valuationSubring
      ∃ φ : O₀ →+* CutRing W.valuationSubring m,
        φ (algebraMap A₀ O₀ t) = red m (ι π) ∧
        (∀ a b, f a = red 8 b → φ (algebraMap A₀ O₀ a) = red m (ι b)) ∧
        ∀ g a, through m (valuationSubringAutOfUniqueExtension k g) (φ a) = φ (g₀ (j g) a)

theorem realize {t : A₀} {π : A₁} {f : A₀ →+* CutRing A₁ 8}
    (hc : Compared B T h L z t π f) : Realized L Gal(E/K) z := by
  obtain ⟨N,hf,ha,hd,hg,j,hj,hb,_⟩ := hc
  exact ⟨N,hf,ha,hd,hg,j,hj.2,hb⟩

variable {q : ℕ}

theorem transfer_split (N : Type) [Field N] [Algebra L N]
    [FiniteDimensional L N] [IsGalois L N]
    (hq : 1 < q) (hb : Nat.card B.residueField = q) (hd : Nat.card (CompleteDVF.residueField D) = q)
    (hz : 0 ≤ z) (hz' : z < 2) (hc : ∀ t, z < t → U₀ t = ⊥)
    {t : A₀} (hi : Irreducible t) (M : Model A₀ O₀ g₀ t)
    {π : A₁} (hp : Irreducible π) {f : A₀ →+* CutRing A₁ 8} (ht : f t = red 8 π)
    {p : Polynomial A₁} (hm : p.Monic) (hn : 0 < p.natDegree)
    (he : p.map (red 8) = M.p.map f)
    [IsSplittingField L N (p.map ι₁)] :
    Compared B T h L z t π f := by
  let : FiniteDimensional B.residueField T.residueField := residue_fin B T
  let : Finite B.residueField := Nat.finite_of_card_ne_zero (by rw [hb]; omega)
  let : Finite (CompleteDVF.residueField D) := Nat.finite_of_card_ne_zero (by rw [hd]; omega)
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
  obtain ⟨φ,hφ,hbase,j,hj,ha⟩ := transport M hp ht he (index_pos D W) hπ v
    (fun _ _ _ => rfl) hv (lift_faithful L N hm) hb'
  have htime : MapsTime φ (ramificationIndex B.toDVF T.toDVF)
      (ramificationIndex (CompleteDVF.toDVF D) W.toDVF) :=
    ⟨_,_,addVal_integerMap_eq_ramificationIndex_of_irreducible B T hi,hπ,hφ⟩
  obtain ⟨hs,hbound⟩ := moved_upper B T D W h k hq hb hd hz hz' hc htime hj ha
  exact ⟨N,inferInstance,inferInstance,inferInstance,inferInstance,j,
    ⟨hj,hs⟩,hbound,φ,hφ,hbase,ha⟩

theorem transfer_field [CharZero L] (hq : 1 < q) (hb : Nat.card B.residueField = q)
    (hd : Nat.card (CompleteDVF.residueField D) = q)
    (hz : 0 ≤ z) (hz' : z < 2) (hc : ∀ t, z < t → U₀ t = ⊥)
    {t : A₀} (hi : Irreducible t) {π : A₁} (hp : Irreducible π)
    {f : A₀ →+* CutRing A₁ 8} (ht : f t = red 8 π) :
    Compared B T h L z t π f := by
  let : FiniteDimensional B.residueField T.residueField := residue_fin B T
  let : Finite B.residueField := Nat.finite_of_card_ne_zero (by rw [hb]; omega)
  obtain ⟨M⟩ := real_orbit h (fun r hr => hc r (hz'.trans hr)) hi
  obtain ⟨p,hm,hn,he⟩ := M.choose_lift f
  let N := (p.map ι₁).SplittingField
  let : IsGalois L N := IsGalois.mk
  exact transfer_split B T h L N hq hb hd hz hz' hc hi M hp ht hm hn he


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
