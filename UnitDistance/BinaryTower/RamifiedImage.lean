module

public import UnitDistance.BinaryTower.BoundedBreak

@[expose] public section

/-! A local Galois 2-extension with the required upper break and
generating representation. All valuation and Taylor data are
constructed from the finite alphabet and sparse equations. -/
namespace UnitDistance.BinaryTower.Ramification.Local
open ValuationTheory.DiscreteValuationField ValuedExtension
open RamificationTheory.HilbertRamification.Higher
open Slope Slope.Coordinates Slope.Coordinates.Place Slope.Coordinates.Cross
set_option autoImplicit false
set_option maxHeartbeats 1580000
noncomputable section

def Limited {K E : Type} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (base : CompleteDVF.{0,0} K) (Z : Cut) : Prop :=
  ∃ target : CompleteDVF.{0,0} E,
    ∃ _he : base.valuation.HasExtension target.valuation,
    ∃ h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      base.toDVF target.toDVF,
    ∀ t : ℝ, (Z.a:ℝ)/Z.b < t → upperRamificationGroupOfUniqueExtension h t = ⊥

variable (B : Type) [Field B] [Fintype B] [CharP B 2] {R : Type} [Ring R] [CharP R 2] [Finite R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L N : ℕ} {Z : Cut}

theorem generated_limited {E : Type} [Field E] [Algebra (Laurent B) E]
    [FiniteDimensional (Laurent B) E] [IsGalois (Laurent B) E] [CharP E 2]
    (hB : Fintype.card B = 64) (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (g : Weights W x) (hz : Anchors Z x L)
    (hgen : Generated (Laurent B) E (pole B x N) (s B) N) :
    Limited (laurentBase B) (E:=E) Z := by
  let b := laurentBase B
  obtain ⟨target,hExt,_⟩ := exists_integralClosure_standard_fundamental_identity (L:=E) b
  letI : IsScalarTower b.valuationSubring target.valuationSubring E :=
    Valuation.valuationSubring_isScalarTower_of_hasExtension b.valuation target.valuation
  letI : Module.Finite b.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable b target
  letI : FiniteDimensional b.residueField target.residueField :=
    residueField_finiteDimensional_of_moduleFinite b target
  letI : Finite b.residueField := Finite.of_injective (residueEquiv B) (residueEquiv B).injective
  have h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      b.toDVF target.toDVF := hasUniqueValuationExtension_of_finite_separable b target
  refine ⟨target,hExt,h,fun t ht => ?_⟩
  exact break_of_generated (B:=B) (target:=target.toDVF) h hB hN hx h₀ hl g hz hgen ht

variable (C : Type) [Field C] [Algebra B C] [Fintype C] {f : ℕ → R →+ k}
    {J : Type} [Fintype J] [DecidableEq J] (ρ : R →+* Matrix J J k) {u : Matrix J J k}

theorem bounded_image (Z : Cut) (r : ℕ) (hB : Fintype.card B = 64) (hC : Fintype.card C = 2^(6*2^r))
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (g : Weights W x)
    (hZ : Anchors Z x L) (hx : ∀ d, x (d+6*2^r) = x d) (hg : Graded W x (6*2^r)) (hd : Dual W x (6*2^r) f)
    (τ : R →+* R) (hτ : ∀ d, x (d+6) = τ (x d))
    (hm : ∀ a, u * ρ (τ a) = ρ a * u) (hc : u^(2^r) = 1) :
    let K := Laurent B
    let N := 6*2^r
    ∃ E : IntermediateField K (AlgebraicClosure K),
      ∃ _fin : FiniteDimensional K E, IsGalois K E ∧ IsPGroup 2 Gal(E/K) ∧
      Limited (laurentBase B) (E:=E) Z ∧ Generated K E (pole B x N) (s B) N ∧
      ∃ _hc : CharP E 2, ∃ π : Gal(E/K) →* Matrix J J E, (∀ S : Subalgebra E (Matrix J J E),
        (∀ σ, π σ ∈ S) → (∀ z, extend E (ρ z) ∈ S) ∧ extend E u ∈ S) ∧
        ∀ σ, ∃ n : ℕ, ∃ a : Matrix J J E, π σ = a * (extend E u)^n ∧
          a - 1 ∈ extSpace E ((extend E).comp ρ) (W 1) := by
  intro K N
  obtain ⟨E,he,ha,hp,hgen,hh,hw⟩ := local_image B C ρ r hB hC h₀ hl g hx hg hd τ hτ hm hc
  exact ⟨E,he,ha,hp,generated_limited B hB (by positivity : 0 < 6*2^r) hx h₀ hl g hZ hgen,
    hgen,hh,hw⟩

end
end UnitDistance.BinaryTower.Ramification.Local
