module

public import UnitDistance.BinaryTower.DiagonalWeight
public import UnitDistance.BinaryTower.DiagonalPair

@[expose] public section

/-! Compute the exact price of all Fox cycles of any finite 2-group,
with any finite generating family. The degree shift is already part of cost. -/
namespace UnitDistance.BinaryTower.Induce
open GroupAugmentation Module Finset
open TenGrowth (k layer)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

open SixGrowth (seen cost hilbert weight_step H_succ first rank_delta rank_map seen_rank)
variable (P : Plan)
variable {U : Type} [Group U] [Fintype U] {d : ℕ}
    (s : Fin d → U)

abbrev cycles := LinearMap.ker (foxMap k U s)

theorem stable_cycles : Stable (cycles s) := by
  intro u x hx
  apply LinearMap.mem_ker.mpr
  have he : foxMap k U s (fun j => delta k u * x j) = delta k u * foxMap k U s x := by
    simp only [foxMap,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,mul_assoc]
  rw [he,LinearMap.mem_ker.mp hx,mul_zero]

variable (hs : Subgroup.closure (Set.range s) = ⊤)
include hs

theorem strict_rank (n : ℕ) :
    (finrank k (power k U (n+1)) : ℝ) +
      finrank k (cycles s ⊓ rows d U n : Submodule k (Vec d U)) =
      d * finrank k (power k U n) := by
  have he := rank_map (rows d U n) (foxMap k U s)
  have he' : (rows d U n).map (foxMap k U s) = power k U (n+1) :=
    foxMap_strict k U s hs n
  have hd : finrank k (rows d U n) = d * finrank k (power k U n) :=
    copies_rank d (power k U n)
  rw [he',hd,inf_comm] at he
  exact_mod_cast he

theorem difference (n : ℕ) :
    seen (rows d U) (cycles s) (n+1) - seen (rows d U) (cycles s) n =
      d * (SixGrowth.layer U n : ℝ) - SixGrowth.layer U (n+1) := by
  rw [rank_delta,rank_delta]
  simp only [mul_sub]
  linarith only [strict_rank s hs n,strict_rank s hs (n+1),
    seen_rank (rows d U) (cycles s) n,seen_rank (rows d U) (cycles s) (n+1)]

theorem cycle_mass (M : ℕ) :
    cost P (rows d U) (cycles s) M =
      1 + d*(P.t:ℝ)*hilbert P U M - hilbert P U (M+1) := by
  induction M with
  | zero =>
    rw [H_succ,first]
    simp [cost,SixGrowth.weighted,hilbert,zero_seen]
  | succ n ih =>
    unfold cost at ih ⊢
    rw [weight_step,difference s hs,ih,H_succ P U (n+1),H_succ P U n,pow_succ]
    ring

theorem exact_cost {M : ℕ} (hu : IsPGroup 2 U) (hm : Nat.card U ≤ M) :
    cost P (rows d U) (cycles s) M = 1 + (d*(P.t:ℝ)-1)*hilbert P U M := by
  have he : SixGrowth.layer U M = 0 := by
    rw [SixGrowth.layer,power_eq_bot_of_card_le U 2 hu M hm,finrank_bot,Nat.zero_sub]
  rw [cycle_mass P s hs,H_succ,he,Nat.cast_zero,zero_mul]
  ring

end
end UnitDistance.BinaryTower.Induce
