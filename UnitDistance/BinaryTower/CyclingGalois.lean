module

public import UnitDistance.BinaryTower.CyclingCross
public import UnitDistance.BinaryTower.TransportTensor

@[expose] public section

/-! Apply the crossed construction to the actual power series solution over a single field. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
open Slope.Coordinates Slope.Coordinates.Fuse Ramification.Compare.Transport
variable {R : Type} [Ring R] [Finite R] [Algebra k R] [CharP R 2]
    {M F K B : Type} [Field M] [Field F] [Field K] [Field B] [Algebra F K] [Algebra B M]
    [Algebra k M] [CharP M 2] {W : ℕ → AddSubgroup R} {x : ℕ → R} {f L l : ℕ}

theorem galois (H : Subgroup Gal(M/B)) [H.Normal]
    (e : PowerSeries k →+* K) (hN : 0 < f*l) (hx : ∀ i, x (i+f*l) = x i)
    (v : field F e x (f*l) →+* M)
    (g : Weights W x) (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥)
    (hX : e PowerSeries.X ∈ (⊥ : IntermediateField F K))
    (hs : ∀ σ : Gal(M/B), σ (v (param F e x (f*l) hX)) = v (param F e x (f*l) hX))
    (τ : R →+* R) (hτ : ∀ i, x (i+f) = τ (x i))
    (u : R) (hu : ∀ t, u * τ t = t * u) (hul : u^l = 1)
    (n : H → ℕ) (ho : n 1 = 0) (hm : ∀ σ γ, n (σ*γ) ≡ n σ + n γ [MOD l])
    (hn : ∀ σ γ, n (MulAut.conjNormal σ γ) = n γ)
    (ha : ∀ (σ : H) (z : M), z^(2^(f*l)) = z → σ.val z = z^(2^(f*n σ))) :
    ∃ π : H →* Ext M R,
      (∀ σ, Signal e (field F e x (f*l)).val.toRingHom v (conjugated e v σ.val)
        x u (n σ) (π σ)) ∧
      ∀ (γ : Gal(M/B)), ∃ a, IsUnit a ∧ ∀ σ : H,
        π (MulAut.conjNormal γ σ) * a = a * Tensor.α R γ (π σ) := by
  let b := basis R
  let ι := (coeR M R).toRingHom
  let Φ := Tensor.Φ R M
  let α : Gal(M/B) → Ext M R →+* Ext M R := Tensor.α R
  let Y := solution b ι e hN hx v
  let Z (σ : Gal(M/B)) := solution b ι e hN hx (conjugated e v σ)
  have hy (j : ℕ) : IsUnit (Y j) := solution_unit b ι e hN hx v g hl j
  have he (σ : Gal(M/B)) (j : ℕ) : ∃ t, Y j * t = Z σ j :=
    (IsUnit.isUnit_iff_mulLeft_bijective.mp (hy j)).2 (Z σ j)
  choose t ht using he
  have sq : Squares (M:=M) ι Φ := by
    intro a r
    change Φ (a • coeR M R r) = a^2 • coeR M R r
    rw [← single,← single]
    rfl
  have hq (σ : Gal(M/B)) := constant_ratio b ι e hN hx v (conjugated e v σ) g h₀ hl
    sq hX (hs σ) (t σ) (ht σ)
  have ht' (σ : Gal(M/B)) : Y 0 * t σ 0 = α σ (Y 0) := by
    rw [ht]
    unfold Y Z solution Frame.pack
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    change σ (v _) • coeR M R (b.vec j) = α σ (v _ • coeR M R (b.vec j))
    rw [← single,← single]
    rfl
  have gen : Φ (ι u) = ι u := by simpa using sq 1 u
  have const (σ : Gal(M/B)) : α σ (ι u) = ι u := by
    change σ (1:M) ⊗ₜ[k] u = (1:M) ⊗ₜ[k] u
    rw [map_one]
  have hrow (r : R) : ι u * ι (τ r) = ι r * ι u := by rw [← map_mul,← map_mul,hu]
  have hpow : ι u ^ l = 1 := by rw [← map_pow,hul,map_one]
  have hact (σ : H) (γ : Gal(M/B)) :
      ι u ^ n σ * t γ 0 = α σ.val (t γ 0) * ι u ^ n σ := by
    rw [show α σ.val (t γ 0) = Φ^[f*n σ] (t γ 0) from
      Tensor.fixed R σ.val (ha σ) _ (Cross.fixed (hq γ).1 (hq γ).2)]
    exact conjugate_power (hq γ).1 gen
      (moved_ratio b ι e hN hx v (conjugated e v γ) g hl τ hτ hrow (t γ) (ht γ)) _
  obtain ⟨π,hπ,hstable⟩ := crossed H (Y 0) α (fun σ => t σ 0) (hy 0)
    (Tensor.mul R) (Tensor.one R B M _) ht' n hpow const ho hm hn hact
  refine ⟨π,fun σ => ⟨t σ.val 0,?_,hπ σ⟩,fun γ => ⟨t γ 0,hstable γ⟩⟩
  exact ⟨readAt F e hN hx 0,Fuse.original e hN hx,hy 0,ht σ.val 0⟩

end

end UnitDistance.BinaryTower.Presentation.Cycling
