module

public import UnitDistance.BinaryTower.LocalCycles
public import UnitDistance.BinaryTower.DiagonalCost
public import UnitDistance.BinaryTower.TenSign

@[expose] public section

/-! One sufficient local condition for all subsequent inductions is
H_U(399/2500) ≥ 15.866. The upper bound on any allowed overshoot is
included in the rational comparison. -/
namespace UnitDistance.BinaryTower.Induce
open GroupAugmentation Module Finset
open TenGrowth (k layer)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

open SixGrowth (cost hilbert)
variable {U G : Type} [Group U] [Group G] [Fintype U] [Fintype G]
    {d e M : ℕ}

def localRows (s : Fin d → U) (f : U →* G) (v : Fin d → Vec e G) :=
  (extended f (cycles s)).map (substitute v)

/-- All images are charged to the original local group, including when
the local homomorphism is neither injective nor surjective. -/
theorem pay (P : Plan) (s : Fin d → U) (f : U →* G) (v : Fin d → Vec e G)
    (hs : Subgroup.closure (Set.range s) = ⊤) (hu : IsPGroup 2 U) (hg : IsPGroup 2 G)
    (hm : Nat.card U ≤ M) (hn : Nat.card G ≤ M) {c : ℝ}
    (hc : 1 ≤ (c + 1 - d*(P.t:ℝ))*hilbert P U M) :
    cost P (rows e G) (localRows s f v) M ≤ c * hilbert P G M := by
  apply extension P f (stable_cycles s) v hu hg hm hn
  rw [exact_cost P s hs hu hm]
  linarith only [hc]

theorem threshold {H : ℝ} (h : 15866/1000 ≤ H) :
    1 ≤ (Ten.allowed + 1 - 7*(tenPlan.t:ℝ))*H := by
  have hf := (Rat.cast_lt (K:=ℝ)).mpr price_F.1
  push_cast at hf
  have hl : (180228612320:ℝ)/10^12 + 1 - 7*(399/2500) ≤
      Ten.allowed + 1 - 7*(tenPlan.t:ℝ) := by
    unfold Ten.allowed
    rw [show (tenPlan.t:ℝ) = 399/2500 by norm_num [tenPlan,t10]]
    linarith only [hf]
  exact le_trans (by norm_num) (mul_le_mul hl h (by norm_num) (by linarith))

theorem ten (s : Fin 7 → U) (f : U →* G) (v : Fin 7 → Vec 12 G)
    (hs : Subgroup.closure (Set.range s) = ⊤) (hu : IsPGroup 2 U) (hg : IsPGroup 2 G)
    (hm : Nat.card U ≤ M) (hn : Nat.card G ≤ M)
    (hh : 15866 / 1000 ≤ hilbert tenPlan U M) :
    cost tenPlan (rows 12 G) (localRows s f v) M ≤ Ten.allowed * hilbert tenPlan G M := by
  apply pay tenPlan s f v hs hu hg hm hn
  rw [Nat.cast_ofNat]
  exact threshold hh

end
end UnitDistance.BinaryTower.Induce
