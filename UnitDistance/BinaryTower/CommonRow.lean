module

public import UnitDistance.BinaryTower.KernelMass

@[expose] public section

/-! A lower bound on the cost of the common row via its linear entries.
All inequalities hold with the ambient filtration on the row space. -/
namespace UnitDistance.BinaryTower.SixGrowth
open Module GroupAugmentation LinearMap Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

variable (P : Plan)

variable {G : Type} [Group G] [Fintype G] {a : ℕ → A k G} {r : ℕ}
    {φ : A k G →ₗ[k] V G}

def tests (φ : A k G →ₗ[k] V G) (a : ℕ → A k G) (r : ℕ) : Prop :=
  ∀ i < r, ∃ j, ∀ x, φ x j = x * a i

theorem detected (ht : tests φ a r) (h : delayed φ) (n : ℕ) :
    (layer G n : ℝ) - b a r n ≤ seen (W G) (LinearMap.range φ) (n+2) -
      seen (W G) (LinearMap.range φ) (n+1) := by
  let U := LinearMap.range φ
  have hm : ∀ x ∈ power k G n, φ x ∈ U ⊓ W G (n+1) :=
    fun x hx => ⟨⟨x,rfl⟩,h n x hx⟩
  have hi : ∀ x ∈ power k G n, φ x ∈ U ⊓ W G (n+2) → x ∈ ann a r n := by
    intro x hx hy
    refine ⟨hx,fun i hv => ?_⟩
    obtain ⟨j,hj⟩ := ht i hv
    rw [← hj]
    exact hy.2 j trivial
  have hc : (finrank k (power k G n):ℝ) + finrank k (U ⊓ W G (n+2) : Submodule k _) ≤
      finrank k (U ⊓ W G (n+1) : Submodule k _) + finrank k (ann a r n) := by
    exact_mod_cast quotient_compare φ hm hi (inf_le_inf_left U (W_anti G (Nat.le_succ _)))
  rw [rank_delta,b]
  unfold U at hc
  linarith only [hc,seen_rank (W G) (LinearMap.range φ) (n+2),
    seen_rank (W G) (LinearMap.range φ) (n+1)]

theorem detected_mass (ht : tests φ a r) (h : delayed φ) (M : ℕ) :
    (P.t:ℝ)^2 * (hilbert P G M - kernel_mass P a r M) ≤ cost P (W G) (LinearMap.range φ) (M+1) := by
  have hp := (Rat.cast_pos (K:=ℝ)).mpr P.pos
  induction M with
  | zero =>
    have hh : hilbert P G 0 - kernel_mass P a r 0 = 0 := by simp [hilbert,kernel_mass]
    rw [hh,mul_zero]
    exact cost_nonneg P _ _ _
  | succ n ih =>
    unfold kernel_mass cost at ih ⊢
    rw [H_succ,sum_range_succ,weight_step]
    have he := mul_le_mul_of_nonneg_left (detected ht h n)
      (by positivity : 0 ≤ (P.t:ℝ)^(n+2))
    rw [pow_add (P.t:ℝ) n 2] at he
    rw [show n+1+1=n+2 by omega,pow_add (P.t:ℝ) n 2]
    linarith only [he,ih]

theorem bottom (hg : IsPGroup 2 G) {M : ℕ} (hm : Nat.card G ≤ M) : W G M = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  apply (Submodule.mem_bot k).mpr
  funext i
  have he := hx i trivial
  change x i ∈ power k G M at he
  rwa [power_eq_bot_of_card_le G 2 hg M hm,Submodule.mem_bot] at he

theorem common_bound (ht : tests φ a r) (h : delayed φ) (hi : Independent a r)
    (hg : IsPGroup 2 G) {M : ℕ} (hm : Nat.card G ≤ M) :
    ((P.t^2*(1-(P.t/(1+P.t))^r) : ℚ) : ℝ)*hilbert P G M ≤ cost P (W G) (LinearMap.range φ) M := by
  have hc := detected_mass P ht h M
  have hd : seen (W G) (LinearMap.range φ) (M+1) = seen (W G) (LinearMap.range φ) M := by
    have he := seen_rank (W G) (LinearMap.range φ) M
    have he' := seen_rank (W G) (LinearMap.range φ) (M+1)
    rw [bottom hg hm] at he
    rw [bottom hg (Nat.le_succ_of_le hm)] at he'
    linarith only [he,he']
  unfold cost at hc ⊢
  rw [weight_step,hd,sub_self,mul_zero,add_zero] at hc
  apply le_trans _ hc
  have he := mul_le_mul_of_nonneg_left (kernel_upper P hi le_rfl M) (sq_nonneg (P.t:ℝ))
  push_cast
  linarith only [he]

end
end UnitDistance.BinaryTower.SixGrowth
