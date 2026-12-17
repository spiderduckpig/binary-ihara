module

public import UnitDistance.BinaryTower.TameSign
public import UnitDistance.BinaryTower.LocalPrice
public import UnitDistance.BinaryTower.GroupPrice

@[expose] public section

/-! Two characters with complementary values force the full elementary lower bound, even upstairs. -/
namespace UnitDistance.BinaryTower.TameGrowth
open GroupAugmentation Finset Module TenGrowth
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

open SixGrowth (Character rank_map hilbert)
variable {U : Type} [Group U]

def read (χ : Character U) : A k U →ₗ[k] k := (augmentation k U).toLinearMap.comp χ.D

theorem read_delta (χ : Character U) (g : U) :
    read χ (delta k g-1) = χ.val g := by
  simp [read,χ.deltaD,χ.one]

theorem read_zero (χ : Character U) {x : A k U} (hx : x ∈ power k U 2) :
    read χ x = 0 := by
  have he := χ.lowers 1 hx
  rw [power_one] at he
  exact he

structure Pair (U : Type) [Group U] where
  χ : Character U
  ψ : Character U
  x : U
  y : U
  a : χ.val x = 1
  b : χ.val y = 0
  c : ψ.val x = 0
  d : ψ.val y = 1

variable [Fintype U] (D : Pair U)
include D

theorem first_pair : 2 ≤ layer U 1 := by
  let f := (read D.χ).prod (read D.ψ)
  have h : (power k U 1).map f = ⊤ := by
    refine eq_top_iff.mpr ?_
    rintro ⟨r,s⟩ _
    have hx : delta k D.x-1 ∈ power k U 1 := by simp [power_one]
    have hy : delta k D.y-1 ∈ power k U 1 := by simp [power_one]
    refine ⟨r • (delta k D.x-1) + s • (delta k D.y-1),
      Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy),?_⟩
    rw [map_add,map_smul,map_smul]
    ext <;> simp [f,read_delta,D.a,D.b,D.c,D.d]
  have he := rank_map (power k U 1) f
  rw [h,finrank_top,finrank_prod,Module.finrank_self] at he
  change 1 + 1 + finrank k (power k U 1 ⊓ LinearMap.ker f : Submodule k (A k U)) =
    finrank k (power k U 1) at he
  have hs : power k U 2 ≤ power k U 1 ⊓ LinearMap.ker f := by
    refine le_inf (power_succ_le k U 1) ?_
    exact fun x hx => LinearMap.mem_ker.mpr (Prod.ext (read_zero D.χ hx) (read_zero D.ψ hx))
  have hk := Submodule.finrank_mono hs
  change 2 ≤ finrank k (power k U 1) - finrank k (power k U 2)
  omega

theorem second_pair : 1 ≤ layer U 2 := by
  have hx : delta k D.x-1 ∈ power k U 1 := by simp [power_one]
  have hy : delta k D.y-1 ∈ power k U 1 := by simp [power_one]
  have hz := mul_mem_add k U hx hy
  have hc : power k U 3 < power k U 2 := by
    refine lt_of_le_not_ge (power_succ_le k U 2) (fun h => ?_)
    have h₁ := read_zero D.ψ (D.χ.lowers 2 (h hz))
    rw [D.χ.leibniz,D.χ.marked D.a] at h₁
    have h₂ : D.χ.D (delta k D.y-1) = 0 := by rw [map_sub,D.χ.deltaD,D.b,zero_smul,D.χ.one,sub_zero]
    rw [h₂,mul_zero,add_zero] at h₁
    rw [mul_sub,mul_one] at h₁
    rw [show delta k D.x * delta k D.y - delta k D.x = (delta k (D.x*D.y)-1) -
      (delta k D.x-1) by rw [delta_mul]; abel,map_sub,read_delta,read_delta,
      D.ψ.add,D.c,D.d] at h₁
    simp at h₁
  have ht := Submodule.finrank_lt_finrank_of_lt hc
  change 1 ≤ finrank k (power k U 2) - finrank k (power k U 3)
  omega

theorem elementary {M : ℕ} (hM : 3 ≤ M) :
    (1+(t18:ℝ))^2 ≤ hilbert tamePlan U M := by
  have ht : (0:ℝ) ≤ t18 := by exact_mod_cast t18_pos.le
  have h₁ : (2:ℝ) ≤ layer U 1 := by exact_mod_cast first_pair D
  have h₂ : (1:ℝ) ≤ layer U 2 := by exact_mod_cast second_pair D
  have hm : hilbert tamePlan U 3 ≤ hilbert tamePlan U M := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM)
    intro n _ _
    rw [show tamePlan.t = t18 from rfl]
    positivity
  refine le_trans ?_ hm
  have h₀ : (layer U 0 : ℝ) = 1 := SixGrowth.first U
  change _ ≤ ∑ i ∈ range 3, (layer U i : ℝ) * (t18:ℝ)^i
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero,h₀]
  linarith only [mul_le_mul_of_nonneg_right h₁ ht, mul_le_mul_of_nonneg_right h₂ (sq_nonneg (t18:ℝ))]

end
end UnitDistance.BinaryTower.TameGrowth
