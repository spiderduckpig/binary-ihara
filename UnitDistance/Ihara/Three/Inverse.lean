module

public import UnitDistance.Ihara.Three.InverseCost
public import UnitDistance.Ihara.Three.InverseRec

@[expose] public section

/-!
# Ordered initial product of the inverse series

At the weight whose set bits are k down to k+1-r, the bit at k+1-r
leaves only one split of cost r. Its left factor is the corresponding
letter. Removing this bit recovers the preceding product.
-/

namespace UnitDistance.Ihara.Three.Operators
open UnitDistance.BinaryTower Slope Leading
open MulOpposite Finset PowerSeries
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

variable {K B : Type} [Field K] [Ring B] [CharP B 2] [Algebra K B]
    {F : Flag K B} {x z : ℕ → B} {k r : ℕ}

private theorem inv_step (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1)
    {j n w : ℕ} {y : B} (hbit : bit (2^j) n) (hd : 2^j ∣ n)
    (hw : w + 2^j = n) (hn : ones n = r+1) (ho : ones w = r)
    (ih : invSeq x w - y ∈ F (r+1)) :
    invSeq x n - x j * y ∈ F (r+1+1) := by
  have hp : 0 < 2^j := by positivity
  have hw' : w ∈ range n := mem_range.mpr (by omega)
  have hs : x j * y = ∑ v ∈ range n, if v=w then x j * y else 0 := by
    rw [sum_ite_eq',ite_eq_left hw']
  rw [inv_rec x hp hbit,hs,← sum_sub_distrib]
  apply Submodule.sum_mem
  intro v hv
  rw [mem_range] at hv
  have hm : invSeq x v ∈ F (ones v) := inv_digits hf hx v
  by_cases he : v=w
  · subst v
    rw [ite_eq_left rfl,show n-w=2^j by omega]
    rw [ho] at hm
    have h₁ := hf.mul (entry_letter hf hx j w) hm
    have h₂ := hf.mul (hx j) ih
    rw [show 2+r=r+1+1 by omega] at h₁
    rw [show 1+(r+1)=r+1+1 by omega] at h₂
    have h := (F (r+1+1)).add_mem h₁ h₂
    rwa [sub_mul,mul_sub,sub_add_sub_cancel] at h
  rw [ite_eq_right he,sub_zero]
  have hu : 0 < n-v := by omega
  have hs' := strict_split (j:=j) (v:=v) hu (by omega) (by rwa [Nat.sub_add_cancel hv.le])
  rw [Nat.sub_add_cancel hv.le,hn] at hs'
  exact hf.anti hs' (hf.mul (entry_mem hf hx j v _ hu) hm)

theorem inv_block (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1)
    (hk : r ≤ k+1) (hz : ∀ i < r, z i = x (k-i)) :
    unop (coeff (2*2^k - 2^(k+1-r)) (P x).inv) - initialP z r ∈ F (r+1) := by
  change invSeq x _ - _ ∈ _
  induction r with
  | zero =>
    rw [Nat.sub_zero,pow_succ',Nat.sub_self,invSeq_zero,initialP,sub_self]
    exact (F _).zero_mem
  | succ r ih =>
    have hr : r ≤ k+1 := by omega
    have he : k+1-(r+1) = k-r := by omega
    have h₁ := block k (r+1) hk
    rw [he] at h₁
    have h₂ := block_ones k (r+1) hk
    rw [he] at h₂
    rw [initialP,hz r (by omega),he]
    refine inv_step hf hx ?_ ?_ ?_ h₂ (block_ones k r hr)
      (ih hr (fun i hi => hz i (by omega)))
    · rw [h₁,bit_mul,pow_succ]
      have : 0 < 2^r := by positivity
      omega
    · rw [h₁]; exact dvd_mul_right _ _
    · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le (k+1) r)
      rw [show k+1-r=k-r+1 by omega,pow_succ (2:ℕ) (k-r),pow_succ' (2:ℕ) k] at hp
      rw [show k+1-r=k-r+1 by omega,pow_succ]
      omega

theorem inv_leading (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1)
    (_hr : 1 ≤ r) (hk : r ≤ k+1) (hz : ∀ i < r, z i = x (k-i)) :
    unop (coeff (2*2^k - 2^(k+1-r)) (P x).inv) - initialP z r ∈ F (r+1) :=
  inv_block hf hx hk hz

end
end UnitDistance.Ihara.Three.Operators
