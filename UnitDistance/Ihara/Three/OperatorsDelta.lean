module

public import UnitDistance.Ihara.Three.OperatorsEval

@[expose] public section

/-!
# Derivatives of the Taylor relations

Since positive Taylor orders have positive augmentation degree, the
right input of each convolution has zero augmentation. Only its
last-letter derivative contributes, with the evaluated operator on
the left.
-/
namespace UnitDistance.Ihara.Three.Operators
open UnitDistance.BinaryTower.Presentation
open UnitDistance.BinaryTower (ones)
open Finset
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B] [Algebra (ZMod 2) B]
    {d i a c m n : ℕ} {F : ℕ → Submodule K B}
variable (r : ℕ) (x : Fin (d+2) → B)

attribute [local instance] char_free

theorem Δ_odd (i : ℕ) (hm : 1 < m) (ho : m%2 = 1) : Δ r x (2^i) (m * 2^i) = 0 := by
  rw [Δ,q_odd _ i hm ho,map_zero]

theorem Δ_boundary (i : ℕ) : Δ r x (2^i) (3 * 2^i) = 0 :=
  Δ_odd r x i (by decide) (by decide)

theorem Δ_zero (ha : 0 < a) : Δ r x a 0 = 0 := by
  rw [Δ,q_zero _ ha,map_zero]

theorem Δ_lt {u : ℕ} (h : u < a) : Δ r x a u = 0 := by
  rw [Δ,q_lt _ h,map_zero]

theorem Δ_weight {r : ℕ} {x : Fin (d+2) → B} (hf : Ranks.Filtered F)
    (hx : ∀ j, x j ∈ F 1) (ha : a ≤ 2^i) (u : ℕ) (h : n+1 ≤ High.weight i u)
    (b : Fin (d+2)) : Δ r x a u b ∈ F n :=
  hf.D_mem hx (down X h (q_weight orbit_filtered (orbit_free r) ha u)) b

theorem Δ_ones {r : ℕ} {x : Fin (d+2) → B} (hf : Ranks.Filtered F)
    (hx : ∀ j, x j ∈ F 1) (a u : ℕ) (b : Fin (d+2)) :
    Δ r x a u b ∈ F (ones u - 1) := by
  by_cases h : 0 < ones u
  · exact hf.D_mem hx (down X (by omega : ones u - 1 + 1 ≤ ones u)
      (q_ones orbit_filtered (orbit_free r) a u)) b
  rw [show ones u - 1 = 0 by omega]
  exact hf.any _

variable [CharP B 2]

theorem D_T (a : ℕ) (z : ℕ → Free (Fin (d+2))) (hz : ∀ u, z u ∈ level X 1) :
    (fun n => Ranks.D x (T (revOrbit (d:=d) r X) a z n)) =
    T (revOrbit r x) a (fun n => Ranks.D x (z n)) := by
  funext n j
  simp only [T_apply_mul,map_sum,T_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine sum_congr rfl (fun u _ => ?_)
  rw [Ranks.D_product _ _ (hz u),eval_entry]

theorem D_T_q (a : ℕ) (hc : 0 < c) :
    (fun n => Ranks.D x (T (revOrbit (d:=d) r X) a (q (revOrbit r X) c) n)) =
    T (revOrbit r x) a (Δ r x c) :=
  D_T r x a _ (q_free r hc)

theorem Δ_idem (ha : 0 < a) : T (revOrbit r x) a (Δ r x a) = Δ r x a := by
  rw [← D_T_q r x _ ha,T_q_idem]
  rfl

theorem Δ_comm (ha : 0 < a) (hc : 0 < c) :
    T (revOrbit r x) a (Δ r x c) = T (revOrbit r x) c (Δ r x a) := by
  rw [← D_T_q r x _ hc,← D_T_q r x _ ha,T_q_comm]

theorem Δ_disjoint (hc : 0 < c) (h : a &&& c = 0) :
    T (revOrbit r x) a (Δ r x c) = Δ r x (a+c) := by
  rw [← D_T_q r x _ hc,T_q_disjoint _ h]
  rfl

end
end UnitDistance.Ihara.Three.Operators
