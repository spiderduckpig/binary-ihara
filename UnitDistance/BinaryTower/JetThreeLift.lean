module

public import UnitDistance.GroupAugmentation

/-! A group representation congruent to one in the first layer sends
each positive augmentation power to the corresponding layer. -/

@[expose] public section

namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

noncomputable section

namespace Cubic
open GroupAugmentation
variable {M U R : Type} [Field M] [Group U] [Ring R] [Algebra M R]
    (F : ℕ → Submodule M R)
    (hm : ∀ i : ℕ, ∀ {x y : R}, x ∈ F i → y ∈ F 1 → x*y ∈ F (i+1))
include hm

theorem filtered (ρ : A M U →ₐ[M] R)
    (hρ : ∀ g, ρ (delta M g) - 1 ∈ F 1)
    (i : ℕ) {x : A M U} (hx : x ∈ power M U (i+1)) :
    ρ x ∈ F (i+1) := by
  have diff (y : A M U) :
      ρ y - (augmentation M U y) • (1 : R) ∈ F 1 := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add,map_add,add_smul,add_sub_add_comm]
      exact Submodule.add_mem _ ha hb
    | single g a =>
      rw [show MonoidAlgebra.single g a = a • delta M g by
        simp [delta,MonoidAlgebra.smul_single],map_smul,map_smul,augmentation_delta,
        smul_eq_mul,mul_one,← smul_sub]
      exact Submodule.smul_mem _ _ (hρ g)
  have first (y : A M U) (hy : augmentation M U y = 0) :
      ρ y ∈ F 1 := by simpa only [hy,zero_smul,sub_zero] using diff y
  induction i generalizing x with
  | zero =>
    rw [zero_add,power_one] at hx
    exact first x hx
  | succ i ih =>
    induction hx using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a,ha,b,hb,rfl⟩ := hv
      rw [map_mul]
      exact hm _ (ih ha) (first b hb)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul t a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem killed {n : ℕ} (hF : F (n+1) = ⊥) (ρ : A M U →ₐ[M] R)
    (hρ : ∀ g, ρ (delta M g) - 1 ∈ F 1) :
    power M U (n+1) ≤ LinearMap.ker ρ.toLinearMap := by
  intro x hx
  have he := filtered F hm ρ hρ n hx
  rw [hF,Submodule.mem_bot] at he
  exact he

/-- The map induced by the represented quotient agrees on all elements,
including the alphabet, with reduction to the truncated algebra. -/
theorem transport {H V : Type} [Group H] [Ring V] [Algebra M V]
    {n : ℕ} (hF : F (n+1) = ⊥)
    (q : H →* U) (π : H →* V) (σ : U →* R)
    (φ : V →ₗ[M] A M U) (ψ : V →ₐ[M] R)
    (hs : Submodule.span M (Set.range π) = ⊤) (hφ : ∀ g, φ (π g) = delta M (q g))
    (hψ : ∀ g, ψ (π g) = σ (q g))
    (hσ : ∀ g, σ g - 1 ∈ F 1) :
    ∃ ρ : A M U →ₐ[M] R, power M U (n+1) ≤ LinearMap.ker ρ.toLinearMap ∧
      ∀ x, ρ (φ x) = ψ x := by
  let ρ := MonoidAlgebra.lift M R U σ
  have hd (g : U) : ρ (delta M g) = σ g := by simp [ρ,delta,MonoidAlgebra.lift_single]
  refine ⟨ρ,killed F hm hF ρ (fun g => by rw [hd]; exact hσ g),?_⟩
  intro x
  have hx : x ∈ Submodule.span M (Set.range π) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    rw [hφ,hd,hψ]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul t x _ hx => rw [map_smul,map_smul,map_smul,hx]

end Cubic
end

end UnitDistance.BinaryTower.Presentation.Cycling
