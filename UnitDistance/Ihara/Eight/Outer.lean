module

public import UnitDistance.Ihara.Eight.OuterCoins

@[expose] public section

/-!
# Lowest-bit commutator

For weights between two and three times the cap A, the A bit is clear.
Commute the lowest-bit operator with the A operator on the unit sequence.
The diagonal extracts the desired coefficient. The only minimal products
put the lowest coin on one side and the remaining coefficient on the other.
-/

namespace UnitDistance.Ihara.Eight
open UnitDistance.BinaryTower Slope
open Three Three.Operators Three.Operators.Leading
open High (weight)
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

variable {K B : Type} [Field K] [Ring B] [CharP B 2] [Algebra K B]
    {F : Flag K B} {x : ℕ → B} {j n a : ℕ}

theorem entry_top (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1)
    (hn : 2^a ≤ n) (v : ℕ) :
    entry x (2^a) v n - q x (2^a) n ∈ F (weight a n+1) := by
  have hp : 0 < 2^a := by positivity
  refine entry_diff hf hx a v n (by omega) ?_
  rintro j rfl
  exact raise_cap (Nat.lt_succ_self _) (by rwa [← pow_succ'])

private theorem outer_left (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1)
    (hj : j < a) (hn : 2*2^a ≤ n) (hd : 2^j ∣ n) (hb : bit (2^j) n) :
    (∑ v ∈ range n, entry x (2^j) v (n-v) * q x (2^a) v)
      - x j * q x (2^a) (n-2^j) ∈ F (weight a n+1) := by
  have hp : 0 < 2^j := by positivity
  have ha : 0 < 2^a := by positivity
  have hw := above_double hj hn hd hb
  have hm : n-2^j ∈ range n := mem_range.mpr (by omega)
  have hs : x j * q x (2^a) (n-2^j) =
      ∑ v ∈ range n, if v=n-2^j then x j * q x (2^a) (n-2^j) else 0 := by
    rw [sum_ite_eq',ite_eq_left hm]
  rw [hs,← sum_sub_distrib]
  apply Submodule.sum_mem
  intro v hv
  rw [mem_range] at hv
  by_cases h : v=n-2^j
  · subst v
    rw [ite_eq_left rfl,show n-(n-2^j)=2^j by omega,← sub_mul]
    have h₁ := hf.mul (entry_letter hf hx j (n-2^j)) (q_mem hf hx a (n-2^j))
    have := drop_coin hj hd hb
    exact hf.anti (by omega) h₁
  rw [ite_eq_right h,sub_zero]
  have hc := split_cap (a:=a) (j:=j) (u:=n-v) (v:=v) hj (by omega) (by omega)
    (by rwa [Nat.sub_add_cancel hv.le])
  rw [Nat.sub_add_cancel hv.le] at hc
  exact hf.anti hc (hf.mul (entry_weight hf hx le_rfl v _) (q_mem hf hx a v))

private theorem outer_right (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1)
    (hj : j < a) (hn : 2*2^a ≤ n) (hd : 2^j ∣ n) (hb : bit (2^j) n) :
    (∑ v ∈ range n, entry x (2^a) v (n-v) * q x (2^j) v)
      - q x (2^a) (n-2^j) * x j ∈ F (weight a n+1) := by
  have hp : 0 < 2^j := by positivity
  have ha : 0 < 2^a := by positivity
  have hw := above_double hj hn hd hb
  have hm : 2^j ∈ range n := mem_range.mpr (by omega)
  have hs : q x (2^a) (n-2^j) * x j =
      ∑ v ∈ range n, if v=2^j then q x (2^a) (n-2^j) * x j else 0 := by
    rw [sum_ite_eq',ite_eq_left hm]
  rw [hs,← sum_sub_distrib]
  apply Submodule.sum_mem
  intro v hv
  rw [mem_range] at hv
  by_cases h : v=2^j
  · subst v
    rw [ite_eq_left rfl,q_letter,← sub_mul]
    have h₁ := hf.mul (entry_top hf hx (show 2^a ≤ n-2^j by omega) (2^j)) (hx j)
    rw [drop_coin hj hd hb] at h₁
    exact h₁
  rw [ite_eq_right h,sub_zero]
  by_cases hz : v=0
  · rw [hz,q_zero x hp,mul_zero]; exact (F _).zero_mem
  have hc := split_cap (a:=a) (j:=j) (u:=v) (v:=n-v) hj (by omega) h
    (by rwa [Nat.add_sub_of_le hv.le])
  rw [Nat.add_sub_of_le hv.le,Nat.add_comm (weight j v)] at hc
  exact hf.anti hc (hf.mul (entry_weight hf hx le_rfl v _) (q_mem hf hx j v))

theorem q_outer (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1)
    (hj : j < a) (hn : 2*2^a ≤ n) (hn' : n < 3*2^a)
    (hd : 2^j ∣ n) (hb : bit (2^j) n) :
    q x (2^a) n - bracket (x j) (q x (2^a) (n-2^j)) ∈ F (High.weight a n+1) := by
  have h := congrFun (T_q_comm x (2^j) (2^a)) n
  rw [T_split,T_split,ite_eq_left hb,ite_eq_right (bit_above hn hn'),add_zero] at h
  simp only [smul_eq_mul] at h
  have hu := (F _).sub_mem (outer_right hf hx hj hn hd hb) (outer_left hf hx hj hn hd hb)
  have hsum (b c d e : B) : (b+c-e) - (b-d) = c + (d-e) := by abel
  rw [← h,hsum] at hu
  rwa [CharTwo.sub_eq_add,bracket]

theorem entry_outer (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1)
    (hj : j < a) (hn : 2*2^a ≤ n) (hn' : n < 3*2^a)
    (hd : 2^j ∣ n) (hb : bit (2^j) n) (v : ℕ) :
    entry x (2^a) v n - bracket (x j) (q x (2^a) (n-2^j)) ∈ F (High.weight a n+1) := by
  have h := (F _).add_mem (entry_top hf hx (show 2^a ≤ n by omega) v)
    (q_outer hf hx hj hn hn' hd hb)
  rwa [sub_add_sub_cancel] at h

end
end UnitDistance.Ihara.Eight
