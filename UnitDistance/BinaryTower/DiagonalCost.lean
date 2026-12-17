module

public import UnitDistance.BinaryTower.DiagonalUpper
public import UnitDistance.BinaryTower.DiagonalLower
public import UnitDistance.BinaryTower.DiagonalWeight

@[expose] public section

/-! Cost per unit of Hilbert mass cannot increase under extension along
an arbitrary map of finite 2-groups, followed by a filtered linear map. -/
namespace UnitDistance.BinaryTower.Induce
open GroupAugmentation Module Finset
open TenGrowth (k layer)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

open SixGrowth (seen cost hilbert weight_le)
variable (P : Plan)
variable {U G : Type} [Group U] [Group G] [Fintype U] [Fintype G] {d e : ℕ}

/-- No injectivity of f and no compatibility between independently
chosen graded bases is required. -/
theorem normalized (f : U →* G) {L : Submodule k (Vec d U)} (hl : Stable L)
    (hu : IsPGroup 2 U) (hg : IsPGroup 2 G)
    {M : ℕ} (hm : Nat.card U ≤ M) (hn : Nat.card G ≤ M) :
    hilbert P U M * cost P (rows d G) (extended f L) M ≤
      hilbert P G M * cost P (rows d U) L M := by
  rw [← convolve P U _ hg M hn,← convolve P G _ hu M hm]
  apply weight_le
  intro n _
  have ht := (lower f hl n M).trans (upper f L n M hg hn)
  unfold seen
  exact_mod_cast ht

def Filtered (F : Vec d G →ₗ[k] Vec e G) : Prop :=
  ∀ n, rows d G n ≤ (rows e G n).comap F

theorem push (F : Vec d G →ₗ[k] Vec e G) (hf : Filtered F)
    (S : Submodule k (Vec d G)) (M : ℕ) :
    cost P (rows e G) (S.map F) M ≤ cost P (rows d G) S M := by
  apply weight_le
  intro n _
  apply Nat.cast_le.mpr
  rw [← Submodule.map_comp]
  apply map_dim
  intro x hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hf n hx.2)

def substitute (v : Fin d → Vec e G) : Vec d G →ₗ[k] Vec e G where
  toFun a j := ∑ i, a i * v i j
  map_add' a b := by funext j; simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c a := by funext j; simp only [Pi.smul_apply,smul_mul_assoc,smul_sum,RingHom.id_apply]

theorem substitute_filtered (v : Fin d → Vec e G) : Filtered (substitute v) := by
  intro n x hx j _
  change (∑ i, x i * v i j) ∈ power k G n
  exact Submodule.sum_mem _ (fun i _ => mul_mem_right k G n _ _ (hx i trivial))

theorem positive (G : Type) [Group G] [Fintype G] {M : ℕ} (hm : Nat.card G ≤ M) :
    0 < hilbert P G M := by
  have ht := (Rat.cast_pos (K:=ℝ)).mpr P.pos
  apply Finset.sum_pos'
  · intro i _
    positivity
  · refine ⟨0,mem_range.mpr ((Nat.card_pos (α:=G)).trans_le hm),?_⟩
    rw [SixGrowth.first,pow_zero,mul_one]
    exact zero_lt_one

theorem extension (f : U →* G) {L : Submodule k (Vec d U)} (hl : Stable L)
    (v : Fin d → Vec e G) (hu : IsPGroup 2 U) (hg : IsPGroup 2 G)
    {M : ℕ} (hm : Nat.card U ≤ M) (hn : Nat.card G ≤ M) {c : ℝ}
    (hc : cost P (rows d U) L M ≤ c * hilbert P U M) :
    cost P (rows e G) ((extended f L).map (substitute v)) M ≤ c * hilbert P G M := by
  refine (push P _ (substitute_filtered v) _ _).trans ?_
  apply le_of_mul_le_mul_left _ (positive P U hm)
  exact (normalized P f hl hu hg hm hn).trans
    ((mul_le_mul_of_nonneg_left hc (positive P G hn).le).trans_eq (by ring))

end
end UnitDistance.BinaryTower.Induce
