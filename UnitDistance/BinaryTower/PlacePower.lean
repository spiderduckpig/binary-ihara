module

public import UnitDistance.BinaryTower.Composite

@[expose] public section

/-! Every automorphism of the normal closure after base change has
2-power order. The proof bounds the action on each conjugate of the
coordinates and on the constants separately. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates.Place
open IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 990000
noncomputable section

variable {F D : Type} [Field F] [Field D] [Algebra F D]
    (K : Type) [Field K] [Algebra F K]
    {M : Type} [Field M] [CharP M 2] [Algebra F M] [Algebra K M] [IsScalarTower F K M]
    {C : Type} [Field C] (i : C →+* M) (v : D →ₐ[F] M)

theorem composite_ext {E : Type} [Field E] [Algebra K E]
    (w : composite K i v →ₐ[K] E) (σ : Gal(E/K))
    (hc : ∀ a, σ (w ⟨_,contains_constants K i v a⟩) = w ⟨_,contains_constants K i v a⟩)
    (hv : ∀ a, σ (w (values K i v a)) = w (values K i v a)) :
    ∀ z, σ (w z) = w z := by
  let P := composite K i v
  let q := σ.toAlgHom.comp w
  have he : P ≤ equalField P q w := by
    apply adjoin_le_iff.mpr
    rintro z (⟨a,rfl⟩|⟨a,rfl⟩)
    · exact (equal_iff P q w (contains_constants K i v a)).mpr (hc a)
    · exact (equal_iff P q w (contains_values K i v a)).mpr (hv a)
  intro z
  exact (equal_iff P q w z.property).mp (he z.property)

variable [CharP K 2] [CharP F 2] {U : Type} [Field U] [Algebra F U] [CharP U 2]
    (e : PowerSeries k →+* U) {R : Type} [Ring R] [CharP R 2] [Fintype C]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L : ℕ}

theorem base_power (r : ℕ) (v : field F e x (6*2^r) →ₐ[F] M)
    (hC : Fintype.card C = 2^(6*2^r))
    (hX : e PowerSeries.X ∈ (⊥ : IntermediateField F U))
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (g : Weights W x)
    (hx : ∀ j, x (j+6*2^r) = x j)
    (hc : ∀ σ : Gal((normalClosure K (composite K i v) M)/K), fixesRoots σ 6) :
    IsPGroup 2 Gal((normalClosure K (composite K i v) M)/K) := by
  let P := composite K i v
  let E := normalClosure K P M
  letI : CharP E 2 := charP_of_injective_ringHom (algebraMap K E).injective 2
  refine isPGroup_iff_pow_pow_eq_one.mpr (fun σ => ⟨r+(L+1),?_⟩)
  rw [pow_add,pow_mul]
  have hq := constants σ (hc σ) r
  apply closure_ext
  intro w
  apply composite_ext K i v w
  · intro a
    apply fixesRoots.power _ hq
    rw [← map_pow w]
    congr 1
    apply Subtype.ext
    change (i a)^(2^(6*2^r)) = i a
    rw [← map_pow,← hC,FiniteField.pow_card]
  · intro a
    let u : field F e x (6*2^r) →ₐ[F] E := (w.restrictScalars F).comp (values K i v)
    have he := fix_field ((σ^(2^r)).restrictScalars F) e (N:=6*2^r) hq
      hX h₀ hl (by positivity) g hx u a
    rw [← AlgEquiv.restrictScalarsHom_apply,← map_pow] at he
    exact he

end
end UnitDistance.BinaryTower.Slope.Coordinates.Place
