module

public import UnitDistance.BinaryTower.Cross

@[expose] public section

/-! Produce the actual group homomorphism from Galois automorphisms,
with an explicit formula for its values on the subgroup fixing the
unramified constants. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates.Cross
open PowerSeries Weights IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section

variable {R : Type*} [Ring R] {I : Type*} [Fintype I] {M A : Type*} [Field M]
    [Ring A] [Algebra M A] (b : Frame I R) (ι : R →+* A)
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L N : ℕ}
    {F K K₀ : Type*} [Field F] [Field K] [Algebra F K] [Field K₀] [Algebra K₀ M]
    (e : PowerSeries k →+* K) (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (v : field F e x N →+* M)

structure Actions (ι : R →+* A) (u : A) (n : Gal(M/K₀) → ℕ) (N : ℕ) where
  Φ : A →+* A
  α : Gal(M/K₀) → A →+* A
  sq : Squares (M:=M) ι Φ
  gen : Φ u = u
  scalars : ∀ σ (a : M) r, α σ (a • ι r) = σ a • ι r
  one : ∀ y, α 1 y = y
  mul : ∀ σ τ y, α (σ*τ) y = α σ (α τ y)
  fixed : ∀ σ y, Φ^[N] y = y → α σ y = Φ^[6*n σ] y

variable {u : A} {n : Gal(M/K₀) → ℕ} (D : Actions ι u n N)

theorem action_solution (σ : Gal(M/K₀)) (j : ℕ) :
    D.α σ (solution b ι e hN hx v j) = solution b ι e hN hx (conjugated e v σ) j := by
  rw [solution,Frame.pack,map_sum,solution,Frame.pack]
  apply Finset.sum_congr rfl
  intro i _
  exact D.scalars σ _ _

variable [CharP M 2] [CharP R 2]

include D in
theorem produce (g : Weights W x) (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥)
    (hX : e X ∈ (⊥ : IntermediateField F K))
    (hs : ∀ σ : Gal(M/K₀), σ (v (param F e x N hX)) = v (param F e x N hX))
    (τ : R →+* R) (hτ : ∀ i, x (i+6) = τ (x i)) (hu : ∀ r, u * ι (τ r) = ι r * u)
    (hc : Clock u n) :
    ∃ (π : Gal(M/K₀) →* A) (a : Gal(M/K₀) → A),
      (∀ σ, π σ = a σ * u^(n σ)) ∧
      (∀ σ, solution b ι e hN hx v 0 * a σ = solution b ι e hN hx (conjugated e v σ) 0) ∧
      (∀ σ, a σ - 1 ∈ extSpace M ι (W 1)) := by
  let Y := solution b ι e hN hx v
  let Z (σ : Gal(M/K₀)) := solution b ι e hN hx (conjugated e v σ)
  have hy (j : ℕ) : IsUnit (Y j) := solution_unit b ι e hN hx v g hl j
  have he (σ : Gal(M/K₀)) (j : ℕ) : ∃ r, Y j * r = Z σ j :=
    (IsUnit.isUnit_iff_mulLeft_bijective.mp (hy j)).2 (Z σ j)
  choose r hr using he
  have hq (σ : Gal(M/K₀)) := constant_ratio b ι e hN hx v (conjugated e v σ) g h₀ hl
    D.sq hX (hs σ) (r σ) (hr σ)
  let a (σ : Gal(M/K₀)) := r σ 0
  have ha (σ : Gal(M/K₀)) : Y 0 * a σ = D.α σ (Y 0) :=
    (hr σ 0).trans (action_solution b ι e hN hx v D σ 0).symm
  have hm (σ : Gal(M/K₀)) : u * a σ = D.Φ^[6] (a σ) * u := by
    exact six (hq σ).1 D.gen (moved_ratio b ι e hN hx v (conjugated e v σ) g hl
      τ hτ hu (r σ) (hr σ))
  obtain ⟨π,hπ⟩ := representation (Y 0) D.α a (hy 0) D.mul (D.one _) ha n hc D.gen hm
    (fun σ γ => D.fixed σ _ (fixed (hq γ).1 (hq γ).2))
  exact ⟨π,a,hπ,fun σ => hr σ 0,fun σ => ratio_mem ι g hl
    (solution_mem b ι e hN hx v g 0) (solution_mem b ι e hN hx (conjugated e v σ) g 0)
    (hr σ 0)⟩

end
end UnitDistance.BinaryTower.Slope.Coordinates.Cross
