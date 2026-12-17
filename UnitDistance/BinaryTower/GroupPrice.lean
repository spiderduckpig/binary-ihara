module

public import UnitDistance.BinaryTower.CommonRow

@[expose] public section

/-! Reduce the price obligation to the actual cycle containment, the four
site estimates and algebraic conditions on seven individual rows. -/
namespace UnitDistance.BinaryTower.SixGrowth
open Module GroupAugmentation LinearMap
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

variable {G : Type} [Group G] [Fintype G]

def row (v : V G) : A k G →ₗ[k] V G where
  toFun x i := x * v i
  map_add' x y := by funext i; exact add_mul _ _ _
  map_smul' c x := by funext i; exact smul_mul_assoc _ _ _

def positive (v : V G) : Prop := ∀ i, augmentation k G (v i) = 0

theorem row_delayed {v : V G} (h : positive v) : delayed (row v) :=
  fun _ _ hx i _ => mul_mem_succ k G hx (h i)

theorem row_mark {v : V G} (h : positive v) (χ : Character G) (g : G)
    (hχ : χ.val g = 1) (hz : ∀ j, (delta k g-1) * v j = 0) : Mark (row v) := by
  refine ⟨row_delayed h,χ,g,hχ,fun x => ?_⟩
  funext j
  change x * (delta k g-1) * v j = 0
  rw [mul_assoc,hz,mul_zero]

theorem price_of_rows {n M : ℕ} (s : Fin 12 → G)
    (hs : Subgroup.closure (Set.range s) = ⊤) (hg : IsPGroup 2 G)
    (hm : Nat.card G ≤ M) (hn : n ≤ M)
    (c d e e' : Submodule k (V G)) (v : Fin 6 → V G) (u : V G)
    (hv : ∀ i, positive (v i))
    (hz : ∀ i, ∃ (χ : Character G) (g : G), χ.val g = 1 ∧ ∀ j, (delta k g-1)*v i j = 0)
    (hu : positive u) (f : ℕ → Fin 12) (hi : Independent (u ∘ f) 4)
    (hl : LinearMap.range (row u) ≤ c) (hr : LinearMap.range (row u) ≤ d ⊔ (e ⊔ e'))
    (hc : cost (sixPlan 29) (W G) c M ≤ (priceC:ℝ) * H G M)
    (hd : cost (sixPlan 29) (W G) d M ≤ (priceD:ℝ) * H G M)
    (he : cost (sixPlan 29) (W G) e M ≤ (priceE:ℝ) * H G M)
    (he' : cost (sixPlan 29) (W G) e' M ≤ (priceE:ℝ) * H G M)
    (hsp : LinearMap.ker (boundary s) ≤
      (c ⊔ (d ⊔ (e ⊔ e'))) ⊔ (⨆ i, LinearMap.range (row (v i))) ⊔ W G n) :
    Priced G n := by
  have ht : tests (row u) (u ∘ f) 4 := fun i _ => ⟨f i,fun _ => rfl⟩
  refine Cover.estimate (G:=G) (M:=M)
    ⟨s,hs,hg,hm,hn,c,d,e,e',fun i => row (v i),?_,hc,hd,he,he',LinearMap.range (row u),
      hl,hr,common_bound (sixPlan 29) ht (row_delayed hu) hi hg hm,hsp⟩
  intro i
  obtain ⟨χ,g,hχ,hg'⟩ := hz i
  exact row_mark (hv i) χ g hχ hg'

end
end UnitDistance.BinaryTower.SixGrowth
