module

public import UnitDistance.Ihara.Eight.KernelSum

@[expose] public section

/-!
# Initial coefficient of the exact multiplier

Off the midpoint of the overlap, either the left deficit or the right
deficit is smaller than half the width. The corresponding cost gains
one letter. At the midpoint combine the iterated bracket and the ordered
initial of the inverse sequence.
-/

namespace UnitDistance.Ihara.Eight
open UnitDistance.BinaryTower (ones)
open Three Three.Operators
open MulOpposite PowerSeries Finset
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
    {F : Flag K B} {x : ℕ → B} {b k a m d v : ℕ}

theorem iter_filtered (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1) (v m : ℕ) :
    iter x v m ∈ F (m+2) := by
  induction m generalizing v with
  | zero => rw [iter,pow_two]; exact hf.mul (i:=1) (j:=1) (hx _) (hx _)
  | succ m ih =>
    have h₁ := hf.mul (hx v) (ih (v-1))
    have h₂ := hf.mul (ih (v-1)) (hx v)
    rw [show 1+(m+2)=m+2+1 by omega] at h₁
    rw [iter]
    exact (F _).sub_mem h₁ h₂

theorem product_filtered (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1) (n : ℕ) :
    initialP x n ∈ F n := by
  induction n with
  | zero => rw [hf.whole]; trivial
  | succ n ih =>
    rw [initialP,show n+1=1+n by omega]
    exact hf.mul (hx n) ih

theorem initial_filtered (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1) (v m : ℕ) :
    initial x v m ∈ F (v+m+3) := by
  rw [initial,show v+m+3=m+2+(v+1) by omega]
  exact hf.mul (iter_filtered hf hx v m) (product_filtered hf hx (v+1))

namespace KernelSum

private theorem strict_cost (hk : a ≤ k) (hm : m ≤ a) (hd : 0 < d)
    (hlt : d < 2^(a+1-m)) (hne : d ≠ 2^(a-m)) :
    k-a+2*m+4 ≤ High.weight a (3*2^a-2^(a+1-m)+d) + ones (2*2^k-d) := by
  have hM : 2^(a+1-m) = 2*2^(a-m) := by rw [show a+1-m=a-m+1 by omega,pow_succ']
  have hR := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le a m)
  rcases lt_or_gt_of_ne hne with h|h
  · have hr := ones_short (show a-m ≤ k+1 by omega) hd h
    by_cases h₀ : m=0
    · have hl : 2 ≤ High.weight a (3*2^a-2^(a+1-m)+d) := weight_ge_of_lt (n:=1) (by omega)
      omega
    have hl := coin_short (u:=3*2^a-2^(a+1-m)+d) (show a+1-m ≤ a by omega)
      (by omega) (by omega)
    omega
  · have hr := ones_short (show a+1-m ≤ k+1 by omega) hd hlt
    have hl := coin_short (u:=3*2^a-2^(a+1-m)+d) (Nat.sub_le a m)
      (by omega) (by omega)
    omega

variable [CharP B 2]

private theorem off_center (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1)
    (hk : a ≤ k) (hm : m ≤ a) (hne : v ≠ b+3*2^k-2^(a-m)) :
    term x b k a m v ∈ F (k-a+2*m+4) := by
  rw [term]
  split
  · rename_i h
    obtain ⟨hv,hu⟩ := h
    have hM := width_le hk m
    have hM' := width_le (le_refl a) m
    unfold point at hu ⊢
    let d := b+3*2^k-v
    have hc := strict_cost hk hm (d:=d) (by unfold d; omega)
      (by unfold d; omega) (by unfold d; omega)
    rw [show 3*2^a-2^(a+1-m)+d=b+3*2^k+3*2^a-2^(a+1-m)-v by unfold d; omega,
      show 2*2^k-d=v-(b+2^k) by unfold d; omega] at hc
    exact hf.anti hc (hf.mul (entry_weight hf hx le_rfl _ _) (inv_digits hf hx _))
  · exact (F _).zero_mem

private theorem center (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1)
    (hk : a ≤ k) (hm : m ≤ a) (b : ℕ) :
    term x b k a m (b+3*2^k-2^(a-m)) - initial (back x k) (k-a+m) m ∈ F (k-a+2*m+4) := by
  have hM : 2^(a+1-m) = 2*2^(a-m) := by rw [show a+1-m=a-m+1 by omega,pow_succ']
  have hp : 0 < 2^(a-m) := by positivity
  have hR := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le a m)
  have hK := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hl : point b k a m-(b+3*2^k-2^(a-m)) = 3*2^a-2^(a-m) := by unfold point; omega
  have hr : b+3*2^k-2^(a-m)-(b+2^k) = 2*2^k-2^(a-m) := by omega
  have h₁ := hf.mul (nested_entry hf hx hm hk (b+3*2^k-2^(a-m)))
    (inv_digits hf hx (2*2^k-2^(a-m)))
  rw [ones_mid hk hm,show m+3+(k-a+1+m)=k-a+2*m+4 by omega] at h₁
  have hi := inv_block (z:=back x k) hf hx (show k-a+m+1 ≤ k+1 by omega) (fun _ _ => rfl)
  rw [show k+1-(k-a+m+1)=a-m by omega] at hi
  have h₂ := hf.mul (iter_filtered hf (x:=back x k) (fun _ => hx _) (k-a+m) m) hi
  rw [show m+2+(k-a+m+1+1)=k-a+2*m+4 by omega] at h₂
  have h := (F _).add_mem h₁ h₂
  rw [sub_mul,mul_sub,sub_add_sub_cancel] at h
  rw [term,ite_eq_left (by omega),hl,hr,initial]
  exact h

theorem lead (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1)
    (hk : a ≤ k) (hm : m ≤ a) (b : ℕ) :
    multiplier x b k a m - initial (back x k) (k-a+m) m ∈ F (k-a+2*m+4) := by
  have hw := point_ge b k a m
  have hc : b+3*2^k-2^(a-m) ∈ range (point b k a m+1) := mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans hw))
  rw [multiplier,← add_sum_erase _ _ hc,add_sub_right_comm]
  refine (F _).add_mem (center hf hx hk hm b) ?_
  exact Submodule.sum_mem _ fun _ hv => off_center hf hx hk hm (mem_erase.mp hv).1

end KernelSum
end
end UnitDistance.Ihara.Eight
