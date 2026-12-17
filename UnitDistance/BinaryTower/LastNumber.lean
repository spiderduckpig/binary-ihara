module

public import UnitDistance.BinaryTower.FrobProduct
public import UnitDistance.BinaryTower.AllDepth

@[expose] public section

/-! Combine the analytic and algebraic inequalities at the actual
valuation. For each nonidentity automorphism the sum of the finite
ramification numbers plus its own number is bounded by e(1+z). -/
namespace UnitDistance.BinaryTower.Ramification.Local
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.HilbertRamification
open ValuationTheory.DiscreteValuationField IsDiscreteValuationRing
open Slope Slope.Coordinates Slope.Hasse
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 610000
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

theorem orbit_integral (j : ℕ) :
    ∃ f : PowerSeries B, embedSeries B E f = (orbitPoly (values h)).coeff j := by
  obtain ⟨a,ha⟩ := integralOrbitPolynomial_coeff_mem_range h a₀ j
  obtain ⟨f,rfl⟩ := (seriesRing B).surjective a
  have hh : (integralOrbitPolynomial h a₀).map (algebraMap O E) = orbitPoly (values h) := by
    unfold integralOrbitPolynomial orbitPoly
    rw [Polynomial.map_prod]
    refine Finset.prod_congr (by ext; simp) ?_
    intro σ _
    rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    rfl
  refine ⟨f,?_⟩
  rw [← hh,Polynomial.coeff_map,← ha]
  rfl

variable [CharP E 2] {Z : Cut}

theorem ramification_numbers (T : Expansion B E)
    (ht : ∀ y, ((localDepth target).scale Z.b).Bounded (Nat.card I₀ * (Z.a:ℤ)) (T.op y))
    {n : ℕ} (hn : 0 < n) (hf : ∀ a : target.residueField, a^(2^n) = a)
    (he : 1 < Nat.card I₀) (σ : G) (hσ : σ ≠ 1) :
    Z.b * ((∑ τ ∈ univ.erase (1 : G), (i₀ τ).toNat) + (i₀ σ).toNat) ≤
      Nat.card I₀ * Z.b + Nat.card I₀ * Z.a := by
  let d := (localDepth target).scale Z.b
  let u : ℤ := Nat.card I₀ * (Z.b:ℤ)
  let r : ℤ := Nat.card I₀ * (Z.a:ℤ)
  have hr : 0 ≤ r := by unfold r; positivity
  have d₁ := depths h
  have hu : 0 < u := mul_pos d₁.pos (by exact_mod_cast Z.den)
  have d₂ : BaseDepth B d u :=
    ⟨hu,d₁.time.scale Z.b,fun f => ((d₁.integral f).scale Z.b).weaken (by simp)⟩
  have hi (τ : G) : d.Over 0 (values h τ) := ((values_int h τ).scale Z.b).weaken (by simp)
  have hb (b : B) : b^(2^n) = b := by
    let v := (algebraMap (laurentBase B).residueField target.residueField).comp
      (residueEquiv B).symm.toRingHom
    apply v.injective
    rw [map_pow,hf]
  have hy : d.Over 1 (values h 1 ^ (2^n) - values h 1) :=
    ((frob_unit h hn hf he 1).scale Z.b).over.weaken (by
      rw [one_mul]; exact_mod_cast Z.den)
  have hs := orbit_first_at d₂ T (values h) 1 (orbit_integral h) n hn hb (hi _) hy
    ((frob_product h hn hf he).scale Z.b)
  have hh := Depth.orbit_bound 1 (orbit_control d₂ T (values h) 1 hr (orbit_integral h))
    (add_pos_of_pos_of_nonneg hu hr) hi (ht _) (T.start _) hs σ hσ
  have ha (τ : G) (hne : τ ≠ 1) :
      d.v (values h 1 - values h τ) = (Z.b:ℤ) * (i₀ τ).toNat :=
    congrArg ((Z.b:ℤ) * ·) (disp_number h hne).2
  have ht' : (∑ τ ∈ univ.erase (1 : G), d.v (values h 1 - values h τ)) =
      (Z.b:ℤ) * ∑ τ ∈ univ.erase (1 : G), ((i₀ τ).toNat:ℤ) := by
    rw [mul_sum]
    exact sum_congr rfl fun τ hτ => ha τ (mem_erase.mp hτ).1
  change (∑ τ ∈ univ.erase (1 : G), d.v (values h 1 - values h τ)) +
    d.v (values h 1 - values h σ) ≤ u+r at hh
  rw [ht',ha σ hσ,← mul_add] at hh
  unfold u r at hh
  exact_mod_cast hh

end
end UnitDistance.BinaryTower.Ramification.Local
