module

public import UnitDistance.BinaryTower.OffOrder
public import UnitDistance.BinaryTower.OrbitModel

@[expose] public section

/-! The orbit of the canonical integral generator supplies a model. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
set_option autoImplicit false
set_option maxHeartbeats 1090000
noncomputable section

open RamificationTheory.HilbertRamification.Higher RamificationTheory.HilbertRamification
open ValuationTheory.DiscreteValuationField UnitDistance.MixedTower.Local
open scoped Classical

variable {K E : Type} [Field K] [Field E] [Algebra K E]
    {base : DVF.{0,0} K} {target : DVF.{0,0} E}
    [base.valuation.HasExtension target.valuation]
    [FiniteDimensional K E] [IsGalois K E]
    [Algebra.IsSeparable base.residueField target.residueField]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      base target)

local instance : Fintype Gal(E/K) := Fintype.ofFinite _
local notation "O" => target.valuationSubring
local notation "A" => base.valuationSubring
local notation "G" => Gal(E/K)
local notation "I₀" => lowerRamificationGroup h 0
local notation "a₀" => chosenRamificationGeneratorOfUniqueExtension h
local notation "g₀" => valuationSubringAutOfUniqueExtension h
local notation "i₀" => intrinsicRamificationNumberOfUniqueExtension h

local notation "ψ" => inverseHerbrandFunctionOfUniqueExtension h
local notation "U" => upperRamificationGroupOfUniqueExtension h
local notation "roots₀" => (fun g : G => g₀ g a₀)

open Polynomial

theorem real_orbit (hc : ∀ r : ℝ, 2 < r → U r = ⊥) {t : A} (ht : Irreducible t) :
    Nonempty (Model A O g₀ t) := by
  have hl : integralOrbitPolynomial h a₀ ∈ Polynomial.lifts (algebraMap A O) := by
    rw [lifts_iff_coeff_lifts]
    exact integralOrbitPolynomial_coeff_mem_range h a₀
  obtain ⟨p,hp,_,hm⟩ := lifts_and_degree_eq_and_monic hl (integralOrbitPolynomial_monic h a₀)
  have he : p.map (algebraMap A O) = labelPoly roots₀ := by
    rw [hp]
    unfold integralOrbitPolynomial labelPoly
    exact prod_congr (by ext; simp) (fun _ _ => rfl)
  exact ⟨⟨a₀,p,hm,he,off_cube h hc ht,
    chosenRamificationGeneratorOfUniqueExtension_adjoin_eq_top h,orbit_injective h,
    ValuedExtension.integerMap_injective base target,fun g a => Subtype.ext (g.commutes (a:K)),
    fun _ _ _ => rfl,fun _ => rfl⟩⟩

end
end UnitDistance.BinaryTower.Ramification.Compare
