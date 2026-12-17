module

public import UnitDistance.BinaryTower.MovedUpper

@[expose] public section

/-! Compare upper groups at any common finite residue cardinal.
This is the residue-independent form of DegreeBridge and MovedUpper. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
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

variable {q : ℕ}

theorem residue_size (hq : 1 < q) (hb : Nat.card B.residueField = q) :
    Nat.card T.residueField = q^f₀ := by
  let : Finite B.residueField := Nat.finite_of_card_ne_zero (by rw [hb]; omega)
  let : FiniteDimensional B.residueField T.residueField := residue_fin B T
  rw [Module.natCard_eq_pow_finrank (K:=B.residueField),hb,residue_rank B T]

theorem bridge (hq : 1 < q) (hb : Nat.card B.residueField = q) (hd : Nat.card D.residueField = q)
    {φ : O₀ →+* CutRing O₁ m₁} (ht : MapsTime φ e₀ e₁)
    {j : Gal(N/L) →* Gal(E/K)} (hj : Function.Injective j) :
    e₀ = e₁ ∧ Function.Surjective j := by
  have he := index_pos B T
  have he' := index_pos D W
  have hm : e₁ < m₁ := by omega
  have hel := le_index φ ht he he' hm
  obtain ⟨g⟩ := residue_lift φ ht he he' hm
  have hR : Nat.card W.residueField = q^f₁ := residue_size D W hq hd
  let : Finite W.residueField := Nat.finite_of_card_ne_zero (by rw [hR]; exact pow_ne_zero _ (by omega))
  have hleq : Nat.card T.residueField ≤ Nat.card W.residueField :=
    Nat.card_le_card_of_injective g g.injective
  rw [residue_size B T hq hb,hR] at hleq
  have hfl := (Nat.pow_le_pow_iff_right hq).mp hleq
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


open UnitDistance.MixedTower.Local
variable [Algebra.IsSeparable B.residueField T.residueField]
    [Algebra.IsSeparable D.residueField W.residueField]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      B.toDVF T.toDVF)
    (k : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      D.toDVF W.toDVF)
local notation "a₀" => valuationSubringAutOfUniqueExtension h
local notation "a₁" => valuationSubringAutOfUniqueExtension k
local notation "D₀" => lowerRamificationGroup h
local notation "D₁" => lowerRamificationGroup k
local notation "U₀" => upperRamificationGroupOfUniqueExtension h
local notation "U₁" => upperRamificationGroupOfUniqueExtension k
local notation "ψ₀" => inverseHerbrandFunctionOfUniqueExtension h
local notation "ψ₁" => inverseHerbrandFunctionOfUniqueExtension k

theorem moved_upper (hq : 1 < q) (hb : Nat.card B.residueField = q) (hd : Nat.card D.residueField = q)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z < 2) (hc : ∀ t, z < t → U₀ t = ⊥)
    {φ : O₀ →+* CutRing O₁ m₁} (ht : MapsTime φ e₀ e₁)
    {j : Gal(N/L) →* Gal(E/K)} (hj : Function.Injective j)
    (ha : ∀ g a, through m₁ (a₁ g) (φ a) = φ (a₀ (j g) a)) :
    Function.Surjective j ∧ ∀ t, z < t → ∀ g ∈ U₁ t, j g = 1 := by
  obtain ⟨he,hs⟩ := bridge B T D W hq hb hd ht hj
  rw [he] at ht
  have hl := moved_lower B T D W h k hz' hc ht he ha
  refine ⟨hs,?_⟩
  intro t ht' g hg
  have hm : j g ∈ U₀ t := lowerRamificationGroup_antitone h
    (moved_psi B T D W h k he hj hl (hz.trans ht'.le)) (hl _ hg)
  rwa [hc t ht',Subgroup.mem_bot] at hm


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
