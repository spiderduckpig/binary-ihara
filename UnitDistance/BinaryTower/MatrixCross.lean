module

public import UnitDistance.BinaryTower.FiniteClock
public import UnitDistance.BinaryTower.Crossed

@[expose] public section

/-! The crossed representation with the clock and extension of scalars
derived from the coefficient fields. The matrix algebra can be any
faithful representation of the target crossed algebra. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates.Cross
open PowerSeries Weights IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 930000
noncomputable section

variable {M K₀ K' : Type*} [Field M] [Field K₀] [Field K'] [Algebra K₀ M]
    [Algebra K' M] [Algebra K₀ K'] [IsScalarTower K₀ K' M] [Normal K₀ M]
    {B₀ B : Type*} [Field B₀] [Field B] [Fintype B₀] [Fintype B] [Algebra B₀ B]
    {A : Type*} [Ring A] {h : ℕ}

theorem acted (j : B₀ →+* K₀) (h₀ : Fintype.card B₀ = 64)
    (i : B →+* K') (hB : Fintype.card B = 2^(6*h)) {u : A} (hu : u^h = 1)
    (ψ : Gal(K'/K₀)) (hψ : ∀ a, ψ (i a) = i (a^64)) :
    ∃ n : Gal(M/K₀) → ℕ, Clock u n ∧
      (∀ σ : Gal(M/K₀), ∀ a : M, a^(2^(6*h)) = a → σ a = a^(2^(6*n σ))) ∧
      (∀ σ : Gal(M/K'), ∃ γ : Gal(M/K₀), u^(n γ) = 1 ∧ ∀ z, γ z = σ z) ∧
      (∃ γ, u^(n γ) = u) := by
  obtain ⟨n,hc,hs,hr,hf⟩ := ticks j h₀ ((algebraMap K' M).comp i) hB hu
  refine ⟨n,hc,hs,fun σ => ⟨σ.restrictScalars K₀,hr _ (fun a => σ.commutes (i a)),
    fun _ => rfl⟩,ψ.liftNormal M,hf _ ?_⟩
  intro a
  rw [RingHom.comp_apply,ψ.liftNormal_commutes,hψ,RingHom.comp_apply]

theorem fixes_inv {t : K'} {s : M} {w : K₀} (hw : algebraMap K₀ K' w = t)
    (hs : algebraMap K' M t * s = 1) (σ : Gal(M/K₀)) : σ s = s := by
  rw [← hw,← IsScalarTower.algebraMap_apply K₀ K' M] at hs
  have hh := congrArg σ hs
  rw [map_mul,σ.commutes,map_one] at hh
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hs) (hh.trans hs.symm)

variable {R : Type*} [Ring R] [CharP R 2] {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (b : Frame I R) (ρ : R →+* Matrix J J k) {u : Matrix J J k}
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L : ℕ} {f : ℕ → R →+ k}
    {F K : Type*} [Field F] [Field K] [Algebra F K] [CharP M 2] [Normal K' M]
    (e : PowerSeries k →+* K) (hN : 0 < 6*h) (hx : ∀ i, x (i+6*h) = x i)
    (v : field F e x (6*h) →+* M)
    {O : Type*} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    [Algebra O K'] [IsFractionRing O K']

include b hN hx in
theorem matrix_crossed {t : O} {P : Ideal O} (hp : P.IsPrime) (ht : t ∈ P) (hu : t ∉ P^2)
    (g : Weights W x) (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (hg : Graded W x (6*h))
    (h' : Dual W x (6*h) f) (hX : e X ∈ (⊥ : IntermediateField F K))
    (hs : algebraMap K' M (algebraMap O K' t) * v (param F e x (6*h) hX) = 1)
    {w : K₀} (hw : algebraMap K₀ K' w = algebraMap O K' t)
    (j : B₀ →+* K₀) (hB₀ : Fintype.card B₀ = 64)
    (i : B →+* K') (hB : Fintype.card B = 2^(6*h))
    (ψ : Gal(K'/K₀)) (hψ : ∀ a, ψ (i a) = i (a^64))
    (τ : R →+* R) (hτ : ∀ d, x (d+6) = τ (x d))
    (hm : ∀ r, u * ρ (τ r) = ρ r * u) (hc : u^h = 1) :
    ∃ π : Gal(M/K₀) →* Matrix J J M, (∀ S : Subalgebra M (Matrix J J M),
      (∀ σ, π σ ∈ S) → (∀ z, extend M (ρ z) ∈ S) ∧ extend M u ∈ S) ∧
      ∀ σ, ∃ n : ℕ, ∃ a, π σ = a * (extend M u)^n ∧
        a - 1 ∈ extSpace M ((extend M).comp ρ) (W 1) := by
  have hh : (extend M u)^h = 1 := by rw [← map_pow,hc,map_one]
  obtain ⟨n,hn,hd,hr,hf⟩ := acted (M:=M) j hB₀ i hB hh ψ hψ
  have ht' (r : R) : extend M u * extend M (ρ (τ r)) = extend M (ρ r) * extend M u := by
    rw [← map_mul,← map_mul,hm]
  exact crossed b ((extend M).comp ρ) e hN hx v (matrices ρ u n hd) hp ht hu g h₀ hl hg h' hX
    hs ((algebraMap K' M).comp i) hB (fixes_inv hw hs) τ hτ ht' hn hr hf

end
end UnitDistance.BinaryTower.Slope.Coordinates.Cross
