module

public import UnitDistance.BinaryTower.ScaleOrder
public import UnitDistance.BinaryTower.InertiaTime

@[expose] public section

/-! Compare degrees in opposite directions. A truncated parameter map
forces both ramification index and residue degree to grow. An injection
on Galois groups bounds their product in the other direction. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
set_option autoImplicit false
set_option maxHeartbeats 1090000
noncomputable section

open ValuationTheory.DiscreteValuationField ValuedExtension
open RamificationTheory.HilbertRamification.Higher

variable {K E L N : Type} [Field K] [Field E] [Field L] [Field N]
    [Algebra K E] [Algebra L N]
    (B : CompleteDVF.{0,0} K) (T : CompleteDVF.{0,0} E)
    (D : CompleteDVF.{0,0} L) (W : CompleteDVF.{0,0} N)
    [B.valuation.HasExtension T.valuation] [D.valuation.HasExtension W.valuation]
    [FiniteDimensional K E] [FiniteDimensional L N]
    [IsGalois K E] [IsGalois L N]

local notation "e₀" => ramificationIndex B.toDVF T.toDVF
local notation "f₀" => residueDegree B.toDVF T.toDVF
local notation "e₁" => ramificationIndex D.toDVF W.toDVF
local notation "f₁" => residueDegree D.toDVF W.toDVF
local notation "m₁" => 4*e₁
local notation "A₀" => B.valuationSubring
local notation "O₀" => T.valuationSubring
local notation "A₁" => D.valuationSubring
local notation "O₁" => W.valuationSubring

theorem residue_fin : FiniteDimensional B.residueField T.residueField := by
  have hp := Module.finrank_pos (R:=K) (M:=E)
  rw [degree_formula B T,residue_rank B T] at hp
  exact FiniteDimensional.of_finrank_pos (Nat.pos_of_mul_pos_left hp)

theorem residue_size (hb : Nat.card B.residueField = 64) :
    Nat.card T.residueField = 64^f₀ := by
  let : Finite B.residueField := Nat.finite_of_card_ne_zero (by rw [hb]; decide)
  let : FiniteDimensional B.residueField T.residueField := residue_fin B T
  rw [Module.natCard_eq_pow_finrank (K:=B.residueField),hb,residue_rank B T]

theorem index_pos : 0 < e₀ := by
  have hp := Module.finrank_pos (R:=K) (M:=E)
  rw [degree_formula B T] at hp
  exact Nat.pos_of_mul_pos_right hp

theorem index_inertia
    [Algebra.IsSeparable B.residueField T.residueField]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      B.toDVF T.toDVF) :
    e₀ = Nat.card (lowerRamificationGroup h 0) := by
  obtain ⟨t,ht⟩ := exists_irreducible A₀
  have hh := LocalFieldTheory.DiscreteValuationField.ValuedExtension.addVal_integerMap_eq_ramificationIndex_of_irreducible
    B T ht
  exact_mod_cast hh.symm.trans (Local.time_order h ht)

theorem bridge (hb : Nat.card B.residueField = 64) (hd : Nat.card D.residueField = 64)
    {φ : O₀ →+* CutRing O₁ m₁} (ht : MapsTime φ e₀ e₁)
    {j : Gal(N/L) →* Gal(E/K)} (hj : Function.Injective j) :
    e₀ = e₁ ∧ Function.Surjective j := by
  have he := index_pos B T
  have he' := index_pos D W
  have hm : e₁ < m₁ := by omega
  have hel := le_index φ ht he he' hm
  obtain ⟨g⟩ := residue_lift φ ht he he' hm
  have hR : Nat.card W.residueField = 64^f₁ := residue_size D W hd
  let : Finite W.residueField := Nat.finite_of_card_ne_zero (by rw [hR]; positivity)
  have hq : Nat.card T.residueField ≤ Nat.card W.residueField :=
    Nat.card_le_card_of_injective g g.injective
  rw [residue_size B T hb,hR] at hq
  have hfl := (Nat.pow_le_pow_iff_right (by decide : 1 < 64)).mp hq
  have hcomp : Nat.card Gal(N/L) ≤ Nat.card Gal(E/K) := Nat.card_le_card_of_injective j hj
  rw [IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank,degree_formula B T,
    degree_formula D W] at hcomp
  have hle := Nat.mul_le_mul hel hfl
  have hf : 0 < f₀ := Nat.pos_of_mul_pos_left ((degree_formula B T) ▸
    (Module.finrank_pos (R:=K) (M:=E)))
  have heq : e₀ = e₁ := le_antisymm hel (Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ hfl).trans hcomp) hf)
  refine ⟨heq,((Nat.bijective_iff_injective_and_card j).mpr ⟨hj,?_⟩).2⟩
  rw [IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank,degree_formula B T,
    degree_formula D W]
  exact le_antisymm hcomp hle

end
end UnitDistance.BinaryTower.Ramification.Compare
