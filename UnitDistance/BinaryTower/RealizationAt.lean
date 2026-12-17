module

public import UnitDistance.BinaryTower.Realization

@[expose] public section

/-! Use an explicit map of ground fields. This is essential when the two
Laurent fields happen to be the same type, with different parameters. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates.Place
open IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

variable {F U : Type} [Field F] [Field U] [Algebra F U] [CharP F 2] [CharP U 2]
    (K : Type) [Field K] [CharP K 2]
    {M : Type} [Field M] [Algebra K M]
    [CharP M 2] [Normal K M] [IsAlgClosed M]
    {C B : Type} [Field C] [Field B] [Fintype C] [Fintype B]
    (i : C →+* M) (j : B →+* K) (e : PowerSeries k →+* U)
    {R : Type} [Ring R] [CharP R 2] [Finite R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L : ℕ}

include j in
theorem realization_at (q : F →+* K) (r : ℕ)
    (hB : Fintype.card B = 64) (hC : Fintype.card C = 2^(6*2^r))
    (hX : e PowerSeries.X ∈ (⊥ : IntermediateField F U))
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (g : Weights W x)
    (hx : ∀ d, x (d+6*2^r) = x d)
    (a : field F e x (6*2^r)) (t : K)
    (hp : ∃ y : F, algebraMap F (field F e x (6*2^r)) y = a ∧ t * q y = 1) :
    ∃ E : IntermediateField K M, FiniteDimensional K E ∧ IsGalois K E ∧ IsPGroup 2 Gal(E/K) ∧
      (∀ c, i c ∈ E) ∧ Generated K E a t (6*2^r) ∧
      ∃ w : field F e x (6*2^r) →+* E, algebraMap K E t * w a = 1 := by
  letI : Algebra F K := q.toAlgebra
  letI : Algebra F M := ((algebraMap K M).comp q).toAlgebra
  letI : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact realization K i j e r hB hC hX h₀ hl g hx a t hp

end
end UnitDistance.BinaryTower.Slope.Coordinates.Place
