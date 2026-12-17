module

public import UnitDistance.BinaryTower.LocalGalois

@[expose] public section

/-! The equal-characteristic local Galois group has an image that
generates the prescribed crossed matrices over its splitting field.
Here the Laurent extension and representation are both constructed. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates.Place
open IntermediateField Cross FiniteField
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

variable (B C : Type) [Field B] [Field C] [Algebra B C] [Fintype B] [Fintype C]
    [CharP B 2] {R : Type} [Ring R] [CharP R 2] [Finite R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L : ℕ} {f : ℕ → R →+ k}
    {J : Type} [Fintype J] [DecidableEq J] (ρ : R →+* Matrix J J k) {u : Matrix J J k}
attribute [local instance] inclusion

theorem local_image (r : ℕ) (hB : Fintype.card B = 64) (hC : Fintype.card C = 2^(6*2^r))
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (g : Weights W x)
    (hx : ∀ d, x (d+6*2^r) = x d) (hg : Graded W x (6*2^r)) (hd : Dual W x (6*2^r) f)
    (τ : R →+* R) (hτ : ∀ d, x (d+6) = τ (x d))
    (hm : ∀ a, u * ρ (τ a) = ρ a * u) (hc : u^(2^r) = 1) :
    let K := Laurent B
    let N := 6*2^r
    ∃ E : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K E ∧ IsGalois K E ∧ IsPGroup 2 Gal(E/K) ∧
      Generated K E (pole B x N) (s B) N ∧
      ∃ _hc : CharP E 2, ∃ π : Gal(E/K) →* Matrix J J E, (∀ S : Subalgebra E (Matrix J J E),
        (∀ σ, π σ ∈ S) → (∀ z, extend E (ρ z) ∈ S) ∧ extend E u ∈ S) ∧
        ∀ σ, ∃ n : ℕ, ∃ a : Matrix J J E, π σ = a * (extend E u)^n ∧
          a - 1 ∈ extSpace E ((extend E).comp ρ) (W 1) := by
  intro K N
  obtain ⟨E,he,ha,hp,⟨j⟩,hgen,v,hv⟩ := local_field B C r hB hC h₀ hl g hx
  refine ⟨E,he,ha,hp,hgen,?_⟩
  letI : Algebra k R := ZMod.algebra _ _
  let b := frame (Module.finBasis k R)
  letI : Algebra (Laurent C) E := j.toRingHom.toAlgebra
  letI : IsScalarTower K (Laurent C) E :=
    IsScalarTower.of_algebraMap_eq (fun z => (j.commutes z).symm)
  letI : Normal (Laurent C) E := Normal.tower_top_of_normal K (Laurent C) E
  letI : CharP K 2 := charP_of_injective_ringHom (algebraMap B K).injective 2
  letI : CharP E 2 := charP_of_injective_ringHom (algebraMap K E).injective 2
  refine ⟨inferInstance,?_⟩
  have ht : algebraMap (Laurent C) E (algebraMap (PowerSeries C) (Laurent C) PowerSeries.X) *
      v (pole B x N) = 1 := by
    rw [show algebraMap (PowerSeries C) (Laurent C) PowerSeries.X =
      algebraMap K (Laurent C) (s B) from (parameter B C).symm,
      ← IsScalarTower.algebraMap_apply K (Laurent C) E]
    exact hv
  exact matrix_crossed b ρ (coeffs B) (by positivity : 0 < 6*2^r) hx v (isPrime C) (inside C)
    (simple C) g h₀ hl hg hd (Coordinates.parameter B) ht (parameter B C) (const B) hB
    (const C) hC (lift B C (frobeniusAlgEquivOfAlgebraic B C)) (lift_frob B C hB) τ hτ hm hc

end
end UnitDistance.BinaryTower.Slope.Coordinates.Place
