module

public import UnitDistance.Ihara.Eight.Data
public import UnitDistance.Ihara.Eight.Outer
public import UnitDistance.Ihara.Three.Bianchi
public import UnitDistance.Ihara.Three.Labels

@[expose] public section

/-!
# The iterated bracket at every available depth

Removing the lowest coin of 3A−A/2ᵐ produces the weight at the preceding
depth. Each removal contributes one outer bracket. At depth zero the
coefficient is the square at weight 2A.
-/

namespace UnitDistance.Ihara.Eight
open UnitDistance.BinaryTower Slope
open Three Three.Operators
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

variable {K B : Type} [Field K] [Ring B] [CharP B 2] [Algebra K B]
    {F : Flag K B} {x : ℕ → B} {m a k : ℕ}

theorem nested_weight (ha : m ≤ a) : High.weight a (3*2^a-2^(a-m)) = m+2 := by
  have hp : 0 < 2^(a-m) := by positivity
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le a m)
  have ht : 0 < 2^a := by positivity
  have hs : 2^a-2^(a-m) = 2^(a-m)*(2^m-1) := by
    rw [Nat.mul_sub,Nat.mul_one,← pow_add,Nat.sub_add_cancel ha]
  have he : 3*2^a-2^(a-m) = 2^a-2^(a-m)+2^a*2 := by omega
  rw [he,High.weight,Nat.add_mul_div_left _ _ ht,Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),hs,times_power_ones,ones_pred]
  omega

private theorem nested_step (ha : m+1 ≤ a) :
    2^(a-(m+1)) ∣ (3*2^a-2^(a-(m+1))) ∧
    bit (2^(a-(m+1))) (3*2^a-2^(a-(m+1))) := by
  let d := a-(m+1)
  have he : 3*2^a-2^d = 2^d*(3*2^(m+1)-1) := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_left_comm,← pow_add,
      show d+(m+1)=a by unfold d; omega]
  change 2^d ∣ (3*2^a-2^d) ∧ bit (2^d) (3*2^a-2^d)
  rw [he,bit_mul,pow_succ (2:ℕ) m]
  have hp : 0 < 2^m := by positivity
  exact ⟨dvd_mul_right _ _,by omega⟩

theorem nested_q (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1)
    (ha : m ≤ a) (hk : a ≤ k) :
    q x (2^a) (3*2^a-2^(a-m)) - iter (back x k) (k-a+m) m ∈ F (m+3) := by
  induction m with
  | zero =>
    rw [Nat.sub_zero,iter,back,show k-(k-a+0)=a by omega,
      show 3*2^a-2^a=2*2^a by omega]
    exact q_square hf hx a
  | succ m ih =>
    have hj : a-(m+1) < a := by omega
    have hp : 0 < 2^(a-(m+1)) := by positivity
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) hj.le
    obtain ⟨hd,hb⟩ := nested_step ha
    have hh := q_outer hf hx hj (n:=3*2^a-2^(a-(m+1))) (by omega) (by omega) hd hb
    have he : 2^(a-m)=2^(a-(m+1))*2 := by
      rw [← pow_succ,show a-(m+1)+1=a-m by omega]
    rw [nested_weight ha,show 3*2^a-2^(a-(m+1))-2^(a-(m+1))=3*2^a-2^(a-m) by omega] at hh
    have h₁ := hf.mul (hx (a-(m+1))) (ih (by omega))
    have h₂ := hf.mul (ih (by omega)) (hx (a-(m+1)))
    rw [show 1+(m+3)=m+3+1 by omega] at h₁
    have h₃ := (F (m+3+1)).sub_mem h₁ h₂
    rw [mul_sub,sub_mul,sub_sub_sub_comm] at h₃
    have hu := (F (m+3+1)).add_mem hh h₃
    rw [bracket,sub_add_sub_cancel] at hu
    rw [iter,show back x k (k-a+(m+1))=x (a-(m+1)) by unfold back; congr 1; omega,
      show k-a+(m+1)-1=k-a+m by omega]
    exact hu

theorem nested_entry (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1)
    (ha : m ≤ a) (hk : a ≤ k) (v : ℕ) :
    entry x (2^a) v (3*2^a-2^(a-m)) - iter (back x k) (k-a+m) m ∈ F (m+3) := by
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le a m)
  have he := entry_top hf hx (show 2^a ≤ 3*2^a-2^(a-m) by omega) v
  rw [nested_weight ha] at he
  have hu := (F (m+3)).add_mem he (nested_q hf hx ha hk)
  rwa [sub_add_sub_cancel] at hu

end
end UnitDistance.Ihara.Eight
