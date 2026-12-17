module

public import UnitDistance.BinaryTower.UpperAt
public import UnitDistance.BinaryTower.LastNumber
public import UnitDistance.BinaryTower.LocalImage

@[expose] public section

/-! The equal-characteristic upper break at the exact cut, using only
the sparse translated equations in the finite filtered algebra. -/
namespace UnitDistance.BinaryTower.Ramification.Local
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.HilbertRamification
open ValuationTheory.DiscreteValuationField IsDiscreteValuationRing
open Slope Slope.Coordinates Slope.Hasse
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section

variable {B E : Type} [Field B] [Field E] [Algebra (Laurent B) E]
    {target : DVF.{0,0} E} [(laurentBase B).valuation.HasExtension target.valuation]
    [FiniteDimensional (Laurent B) E] [IsGalois (Laurent B) E]
    [Algebra.IsSeparable (laurentBase B).residueField target.residueField]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      (laurentBase B).toDVF target)

local instance : Fintype Gal(E/Laurent B) := Fintype.ofFinite _
local notation "O" => target.valuationSubring
local notation "A" => CompleteDVF.valuationSubring (laurentBase B)
local notation "G" => Gal(E/Laurent B)
local notation "I₀" => lowerRamificationGroup h 0
local notation "D₀" => localDepth target
local notation "a₀" => chosenRamificationGeneratorOfUniqueExtension h
local notation "g₀" => valuationSubringAutOfUniqueExtension h
local notation "i₀" => intrinsicRamificationNumberOfUniqueExtension h

open Slope.Coordinates.Place ValuedExtension
variable [Fintype B] [CharP B 2] [CharP E 2] {R : Type} [Ring R] [CharP R 2] [Finite R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L N : ℕ} {Z : Cut}

theorem break_of_generated (hB : Fintype.card B = 64)
    [FiniteDimensional (laurentBase B).residueField target.residueField]
    (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (g : Weights W x) (hz : Anchors Z x L)
    (hgen : Generated (Laurent B) E (pole B x N) (s B) N)
    {t : ℝ} (ht : (Z.a:ℝ)/Z.b < t) : upperRamificationGroupOfUniqueExtension h t = ⊥ := by
  obtain ⟨T⟩ := expand B E
  have d := depths h
  have d' : BaseDepth B ((localDepth target).scale Z.b) ((Nat.card I₀:ℤ)*Z.b) :=
    ⟨mul_pos d.pos (by exact_mod_cast Z.den),d.time.scale _,fun f =>
      ((d.integral f).scale Z.b).weaken (by simp)⟩
  have hty := all_depth d' T hB d.pos.le hN hx h₀ hl g hz hgen
  let k' := (laurentBase B).residueField
  let l' := target.residueField
  letI : Fintype k' := Fintype.ofEquiv B (residueEquiv B).symm.toEquiv
  letI : Finite l' := Module.finite_of_finite k'
  letI : Fintype l' := Fintype.ofFinite l'
  have hq : Fintype.card k' = 2^6 := by
    rw [Fintype.card_congr (residueEquiv B).toEquiv,hB]; decide
  have hn := Nat.mul_pos (by decide : 0 < 6) (Module.finrank_pos (R:=k') (M:=l'))
  have hf (a : l') : a^(2^(6*Module.finrank k' l')) = a := by
    rw [pow_mul,← hq,← Module.card_eq_pow_finrank,FiniteField.pow_card]
  exact upper_at h (Z:=Z) (ramification_numbers h T hty hn hf) ht

end
end UnitDistance.BinaryTower.Ramification.Local
