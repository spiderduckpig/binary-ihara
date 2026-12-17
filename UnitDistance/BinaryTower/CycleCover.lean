module

public import UnitDistance.BinaryTower.CyclicCost

@[expose] public section

/-! The cycle containment and four site bounds imply the full price
estimate. The omitted rows, six marks and intersection are accounted
for here. -/
namespace UnitDistance.BinaryTower.SixGrowth
open Module GroupAugmentation LinearMap
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

variable {G : Type} [Group G] [Fintype G]

structure Cover (G : Type) [Group G] [Fintype G] (n M : ℕ) where
  s : Fin 12 → G
  generating : Subgroup.closure (Set.range s) = ⊤
  group : IsPGroup 2 G
  length : Nat.card G ≤ M
  depth : n ≤ M
  c : Submodule k (V G)
  d : Submodule k (V G)
  e : Submodule k (V G)
  e' : Submodule k (V G)
  φ : Fin 6 → A k G →ₗ[k] V G
  mark : ∀ i, Mark (φ i)
  c_price : cost (sixPlan 29) (W G) c M ≤ (priceC:ℝ) * H G M
  d_price : cost (sixPlan 29) (W G) d M ≤ (priceD:ℝ) * H G M
  e_price : cost (sixPlan 29) (W G) e M ≤ (priceE:ℝ) * H G M
  e'_price : cost (sixPlan 29) (W G) e' M ≤ (priceE:ℝ) * H G M
  common : Submodule k (V G)
  common_left : common ≤ c
  common_right : common ≤ d ⊔ (e ⊔ e')
  lower : (Six.dependence 4:ℝ)*H G M ≤ cost (sixPlan 29) (W G) common M
  spans : LinearMap.ker (boundary s) ≤
    (c ⊔ (d ⊔ (e ⊔ e'))) ⊔ (⨆ i, LinearMap.range (φ i)) ⊔ W G n

namespace Cover
variable {n M : ℕ} (A : Cover G n M)

include A

theorem estimate : Priced G n := by
  let P := sixPlan 29
  let F := cost P (W G)
  let E := A.e ⊔ A.e'
  let D := A.d ⊔ E
  let J := ⨆ i, LinearMap.range (A.φ i)
  have hm := charge P A.mark M
  rw [Nat.cast_ofNat] at hm
  refine ⟨M,F A.c M,F A.d M,F E M,F J M,F A.common M,A.c_price,A.d_price,
    ?_,hm,A.lower,?_⟩
  · have h := cost_sup P (W G) A.e A.e' M
    dsimp only [F,E,P]
    dsimp only [P] at h
    linarith only [h,A.e_price,A.e'_price]
  · have hu := cost_mono P (W G) A.spans M
    have hc := cost_mono P (W G) (le_inf A.common_left A.common_right) M
    have ht := mass_identity P A.s A.generating A.group A.length
    have hd := deep_le P G A.depth
    have hp := cost_sup P (W G) ((A.c ⊔ D) ⊔ J) (W G n) M
    have hq := cost_sup P (W G) (A.c ⊔ D) J M
    have hr := cost_add P (W G) A.c D M
    have hs := cost_sup P (W G) A.d E M
    dsimp only [F,D,E,J,P] at *
    change 1 = (1-12*T)*H G M + cost (sixPlan 29) (W G) (LinearMap.ker (boundary A.s)) M at ht
    change cost (sixPlan 29) (W G) (W G n) M ≤ tail G n M at hd
    linarith only [hu,hc,ht,hd,hp,hq,hr,hs]

end Cover
end
end UnitDistance.BinaryTower.SixGrowth
