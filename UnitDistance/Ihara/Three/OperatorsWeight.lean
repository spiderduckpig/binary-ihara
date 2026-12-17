module

public import UnitDistance.Ihara.Three.OperatorsData
public import UnitDistance.Ihara.Ranks.Top
public import UnitDistance.Ihara.Ranks.Basic

@[expose] public section

/-!
# Filtration of reversed Taylor coefficients

The least binary length at weight u is the population count. With a cap
2^i on letter weights, all bits at or above i must instead be paid for
in copies of 2^i. Both bounds hold for every matrix entry.
-/
namespace UnitDistance.Ihara.Three.Operators
open UnitDistance.BinaryTower (ones)
open UnitDistance.BinaryTower.Slope (Weights)
open MulOpposite Finset
set_option autoImplicit false
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
    {F : ℕ → Submodule K B} {x : ℕ → B} {i a u m : ℕ}

def oppFlag (F : ℕ → Submodule K B) (n : ℕ) : AddSubgroup Bᵐᵒᵖ :=
  (F n).toAddSubgroup.comap opAddEquiv.symm.toAddMonoidHom

variable (hf : Ranks.Filtered F) (hx : ∀ j, x j ∈ F 1)
include hf hx

theorem opp_weights : Weights (oppFlag F) (fun j => op (x j)) where
  unit := by change (1 : B) ∈ F 0; rw [hf.whole]; trivial
  anti := fun _ _ h z hz => hf.anti h (show unop z ∈ _ from hz)
  mul := by
    intro i j u v hu hv
    change unop (u*v) ∈ F (i+j)
    rw [unop_mul,Nat.add_comm]
    exact hf.mul hv hu
  letters := hx

variable [CharP B 2]

theorem q_weight (ha : a ≤ 2^i) (u : ℕ) : q x a u ∈ F (High.weight i u) := by
  by_cases hp : 0 < a
  · exact High.weight_support (opp_weights hf hx) i u a hp ha
  rw [show a = 0 by omega,q_index_zero]
  split
  · subst u
    have he : ones 0 = 0 := by decide +kernel
    simp [High.weight,he,hf.whole]
  · exact Submodule.zero_mem _

theorem entry_weight (ha : a ≤ 2^i) (v u : ℕ) : entry x a v u ∈ F (High.weight i u) := by
  refine Submodule.sum_mem _ (fun h _ => ?_)
  split
  · exact q_weight hf hx ((Nat.sub_le _ _).trans ha) _
  · exact Submodule.zero_mem _

theorem q_ones (a u : ℕ) : q x a u ∈ F (ones u) :=
  (opp_weights hf hx).digits _ _

theorem entry_ones (a v u : ℕ) : entry x a v u ∈ F (ones u) := by
  refine Submodule.sum_mem _ (fun h _ => ?_)
  split
  · exact q_ones hf hx _ _
  · exact Submodule.zero_mem _

theorem q_bound (ha : a ≤ 2^i) (hu : m * 2^i ≤ u) : q x a u ∈ F m :=
  hf.anti (le_trans ((Nat.le_div_iff_mul_le (by positivity : 0 < 2^i)).mpr hu)
    (Nat.le_add_right _ _)) (q_weight hf hx ha u)

theorem entry_bound (ha : a ≤ 2^i) (hu : m * 2^i ≤ u) (v : ℕ) : entry x a v u ∈ F m :=
  hf.anti (le_trans ((Nat.le_div_iff_mul_le (by positivity : 0 < 2^i)).mpr hu)
    (Nat.le_add_right _ _)) (entry_weight hf hx ha v u)

theorem entry_dvd (ha : a ≤ 2^i) (hu : 0 < u) {j : ℕ} (hd : 2^(i+j) ∣ u) (v : ℕ) :
    entry x a v u ∈ F (2^j) := by
  apply entry_bound hf hx ha _ v
  rw [Nat.mul_comm,← pow_add]
  exact Nat.le_of_dvd hu hd

theorem T_tail (ha : a ≤ 2^i) (z : ℕ → B) (n : ℕ) (S : Finset ℕ)
    (hS : ∀ v ∈ S, m * 2^i ≤ n-v) :
    (∑ v ∈ S, entry x a v (n-v) * z v) ∈ F m := by
  refine Submodule.sum_mem _ (fun v hv => ?_)
  have hz : z v ∈ F 0 := by rw [hf.whole]; trivial
  exact hf.mul (entry_bound hf hx ha (hS v hv) _) hz

end
end UnitDistance.Ihara.Three.Operators
