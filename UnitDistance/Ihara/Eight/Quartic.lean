module

public import UnitDistance.Ihara.Eight.Outer

@[expose] public section

/-!
# The fourth power at every scale

Apply idempotence at four times the cap. Nonmultiples of the cap cost
at least five letters across the split. At three times the cap the
unshifted coefficient vanishes by normalization. This leaves precisely
the product of the two square initials.
-/

namespace UnitDistance.Ihara.Eight
open UnitDistance.BinaryTower Slope
open Three Three.Operators Three.Operators.Leading
open High (weight)
open Finset
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

variable {K B : Type} [Field K] [Ring B] [CharP B 2] [Algebra K B]
    {F : Flag K B} {x : ℕ → B} {a v : ℕ}

private theorem fourth_cost (hv : v < 4*2^a) (hp : 0 < v)
    (h₁ : v ≠ 2^a) (h₂ : v ≠ 2*2^a) (h₃ : v ≠ 3*2^a) :
    5 ≤ weight a (4*2^a-v) + weight a v := by
  obtain ⟨t,ht,ht'⟩ : ∃ t : ℕ, t*2^a < v ∧ v < (t+1)*2^a := by
    by_cases ha : v < 2^a
    · exact ⟨0,by omega,by omega⟩
    by_cases hb : v < 2*2^a
    · exact ⟨1,by omega,by omega⟩
    by_cases hc : v < 3*2^a
    · exact ⟨2,by omega,by omega⟩
    exact ⟨3,by omega,by omega⟩
  have h : t < 4 := (Nat.mul_lt_mul_right (by positivity : 0 < 2^a)).mp (ht.trans hv)
  have hs := weight_ge_of_lt ht
  have hu : 3-t+1 ≤ weight a (4*2^a-v) := weight_ge_of_lt (by
    rw [Nat.sub_mul]; rw [Nat.add_mul,Nat.one_mul] at ht'; omega)
  omega

private theorem q_third (x : ℕ → B) (a : ℕ) : q x (2^a) (3*2^a) = 0 := by
  rw [q,P,boundary,MulOpposite.unop_zero]

private theorem fourth_mid (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1) (a : ℕ) :
    entry x (2^a) (2*2^a) (2*2^a) * q x (2^a) (2*2^a) - x a ^ 4 ∈ F 5 := by
  have h₁ := hf.mul (entry_square hf hx a (2*2^a))
    (q_bound hf hx (a:=2^a) le_rfl (show 2*2^a ≤ 2*2^a from le_rfl))
  have h₂ := hf.mul (show x a^2 ∈ F 2 by rw [pow_two]; exact hf.mul (hx a) (hx a))
    (q_square hf hx a)
  have h := (F 5).add_mem h₁ h₂
  rw [sub_mul,mul_sub,sub_add_sub_cancel,← pow_add] at h
  exact h

theorem q_quartic (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1) (a : ℕ) :
    q x (2^a) (4*2^a) - x a ^ 4 ∈ F 5 := by
  have hp : 0 < 2^a := by positivity
  have hb : ¬ bit (2^a) (4*2^a) := by rw [Nat.mul_comm 4,bit_mul]; decide
  have h := congrFun (T_q_idem x (2^a)) (4*2^a)
  rw [T_split,ite_eq_right hb,add_zero] at h
  simp only [smul_eq_mul] at h
  have hs : x a ^ 4 =
      ∑ v ∈ range (4*2^a), if v=2*2^a then x a ^ 4 else 0 := by
    rw [sum_ite_eq',ite_eq_left (mem_range.mpr (by omega))]
  rw [← h,hs,← sum_sub_distrib]
  apply Submodule.sum_mem
  intro v hv
  rw [mem_range] at hv
  by_cases h₂ : v=2*2^a
  · subst v
    rw [ite_eq_left rfl,show 4*2^a-2*2^a=2*2^a by omega]
    exact fourth_mid hf hx a
  rw [ite_eq_right h₂,sub_zero]
  by_cases h₀ : v=0
  · rw [h₀,q_zero x hp,mul_zero]; exact (F _).zero_mem
  by_cases h₃ : v=3*2^a
  · rw [h₃,q_third,mul_zero]; exact (F _).zero_mem
  by_cases h₁ : v=2^a
  · subst v
    rw [show 4*2^a-2^a=3*2^a by omega,q_letter]
    have hh := entry_top hf hx (show 2^a ≤ 3*2^a by omega) (2^a)
    rw [q_third,sub_zero] at hh
    have he : 3 ≤ weight a (3*2^a) := weight_ge_of_lt (n:=2) (by omega)
    exact hf.anti (by omega) (hf.mul hh (hx a))
  exact hf.anti (fourth_cost hv (by omega) h₁ h₂ h₃)
    (hf.mul (entry_weight hf hx le_rfl v _) (q_mem hf hx a v))

end
end UnitDistance.Ihara.Eight
