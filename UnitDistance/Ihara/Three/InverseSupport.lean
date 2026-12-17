module

public import UnitDistance.Ihara.Three.Operators
public import UnitDistance.Ihara.Three.OperatorsWeight
public import UnitDistance.Ihara.Three.Flags
public import UnitDistance.Ihara.Three.RawOrderSupport

@[expose] public section

/-!
# Leading terms of the triangular operators

With Taylor index a power of two, every positive mask shift lowers the
cap on the available letters by a factor of two. This isolates the
unshifted contribution at the first letter and at its square.
-/

namespace UnitDistance.Ihara.Three.Operators
open UnitDistance.BinaryTower Slope Slope.Weights
open MulOpposite Finset
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
    {F : Flag K B} {x : ℕ → B}

namespace Leading

variable [CharP B 2]

theorem q_mem (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1) (k u : ℕ) :
    q x (2^k) u ∈ F (High.weight k u) :=
  q_weight hf hx le_rfl u

theorem entry_mem (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1) (k v u : ℕ) (_hu : 0 < u) :
    entry x (2^k) v u ∈ F (High.weight k u) :=
  entry_weight hf hx le_rfl v u

theorem entry_diff (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1)
    (k v u : ℕ) (hu : 0 < u) {n : ℕ} (hle : ∀ j, k=j+1 → n ≤ High.weight j u) :
    entry x (2^k) v u - q x (2^k) u ∈ F n := by
  have hs : q x (2^k) u = ∑ h ∈ range (2^k+1), if h=0 then q x (2^k) u else 0 := by
    simp
  rw [entry,hs,← sum_sub_distrib]
  apply Submodule.sum_mem
  intro h _
  by_cases hh : h=0
  · simp [hh,bit]
  rw [ite_eq_right hh,sub_zero]
  split
  · by_cases ha : 0 < 2^k-h
    · obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := by
        cases k with
        | zero => simp at ha; omega
        | succ j => exact ⟨j,rfl⟩
      exact hf.anti (hle j rfl)
        (show q x (2^(j+1)-h) u ∈ F (High.weight j u) from
          weight_support_lt (opp_weights hf hx) j u ha (by omega))
    rw [show 2^k-h=0 by omega,q_index_zero,ite_eq_right hu.ne']
    exact (F _).zero_mem
  · exact (F _).zero_mem

theorem q_letter (x : ℕ → B) (k : ℕ) : q x (2^k) (2^k) = x k := by
  rw [q,P,qc_value _ (by positivity),qc_diag _ (by positivity),pc_power,unop_op]

theorem entry_letter (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1) (k v : ℕ) :
    entry x (2^k) v (2^k) - x k ∈ F 2 := by
  have hh : ∀ j, k=j+1 → 2 ≤ High.weight j (2^k) := by
    rintro j rfl
    exact weight_ge_of_lt (n:=1) (by rw [pow_succ]; have : 0 < 2^j := (by positivity); omega)
  have h := entry_diff hf hx k v (2^k) (by positivity) hh
  rwa [q_letter] at h

omit [CharP B 2] in
private theorem one_two (y : ℕ → Bᵐᵒᵖ) : qc y 1 2 = y 0 * y 0 := by
  have hp : pc y 1 = y 0 := pc_power y 0
  rw [qc_pos y 1 (by decide : 0 < 2),ite_eq_right (by decide),zero_add,resto,sum_range_succ,
    sum_range_succ,sum_range_zero,qc_zero,zero_mul,zero_add,zero_add,qc_diag y (by decide : 0 < 1)]
  exact congrArg₂ (· * ·) hp hp

end Leading

open Leading
variable [CharP B 2]

theorem q_square (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1) (k : ℕ) :
    q x (2^k) (2*2^k) - x k ^ 2 ∈ F 3 := by
  have h := (opp_weights hf hx).scale_many (b:=2) (k:=1) (by decide) (by decide) 1 k
  rw [mul_one,one_two,show shiftLetters (fun i => op (x i)) k 0 = op (x k) by
    simp [shiftLetters]] at h
  rw [q,P,qc_value _ (by positivity),pow_two,Nat.mul_comm 2]
  exact h

theorem entry_square (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1) (k v : ℕ) :
    entry x (2^k) v (2*2^k) - x k ^ 2 ∈ F 3 := by
  have hh : ∀ j, k=j+1 → 3 ≤ High.weight j (2*2^k) := by
    rintro j rfl
    exact weight_ge_of_lt (n:=2) (by rw [pow_succ]; have : 0 < 2^j := (by positivity); omega)
  have h := (F 3).add_mem (entry_diff hf hx k v (2*2^k) (by positivity) hh) (q_square hf hx k)
  rwa [sub_add_sub_cancel] at h

end
end UnitDistance.Ihara.Three.Operators
