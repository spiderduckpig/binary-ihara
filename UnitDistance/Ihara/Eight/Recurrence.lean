module

public import UnitDistance.Ihara.Eight.Recurrence.Flags
public import UnitDistance.Ihara.Eight.Prices.Basic

@[expose] public section

/-!
# Deficit of a chain of coefficient ideals

The deficit is measured from the actual first letter ideal at each
position. Adjoining the same side space can only decrease a deficit.
Right multiplication by that letter then costs one power of the weight.
This gives the finite sum in (21) for position-dependent complements.
-/

namespace UnitDistance.Ihara.Eight
open Three Finset
set_option autoImplicit false

variable {K B : Type} [Field K] [Ring B] [Algebra K B] [FiniteDimensional K B]
    {F : Flag K B} {z : ℕ → B} {t : ℚ} {L q : ℕ}

namespace Recurrence

/-- Total charge for the next n side spaces, starting at v. -/
def loss (t : ℚ) (d : ℕ → ℚ) (v n : ℕ) : ℚ :=
  ∑ i ∈ range n, t^(i+1) * d (v+i)

theorem loss_succ (t : ℚ) (d : ℕ → ℚ) (v n : ℕ) :
    loss t d v (n+1) = t * d v + t * loss t d (v+1) n := by
  unfold loss
  rw [sum_range_succ', add_comm, mul_sum]
  simp only [Nat.add_zero, Nat.zero_add, pow_one]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show v+(i+1) = v+1+i by omega, pow_succ' t (i+1), mul_assoc]

/-- The one-step estimate uses the complement bound at the current
position only. It preserves the common Hilbert factor without division. -/
theorem step (hf : Ranks.Filtered F) (ht : 0 < t) (hz : ∀ i, z i ∈ F 1)
    (v n : ℕ) {d : ℚ}
    (hb : (1-d) * Ranks.hilbert F t L ≤ sz F t L (side F z v ⊔ ideal F 1 (z (v+1)))) :
    sz F t L (ideal F 1 (z v)) - sz F t L (chain F z v (n+2)) ≤
      t * d * Ranks.hilbert F t L +
        t * (sz F t L (ideal F 1 (z (v+1))) - sz F t L (chain F z (v+1) (n+1))) := by
  have hu := ((valid_chain hf hz (v+1) (n+1)).sup (valid_side hf hz v)).le
  have hr := sz_right_sub_le F L (z v) ht.le hu
  have hs := sz_sup_sub_le F L (side F z v) ht.le (chain_le_ideal hf hz (v+1) n)
  rw [sz_self_of_ne_zero hf ht.ne' L] at hr
  rw [sup_comm] at hb
  rw [chain]
  linarith only [hr, mul_le_mul_of_nonneg_left hb ht.le, mul_le_mul_of_nonneg_left hs ht.le]

/-- A chain with n+1 letters uses exactly n side estimates. The last
letter is the reference ideal for the base case. -/
theorem deficit (hf : Ranks.Filtered F) (ht : 0 < t) (hz : ∀ i, z i ∈ F 1)
    (d : ℕ → ℚ) (v n : ℕ)
    (hb : ∀ i, v ≤ i → i < v+n → (1-d i) * Ranks.hilbert F t L ≤
      sz F t L (side F z i ⊔ ideal F 1 (z (i+1)))) :
    sz F t L (ideal F 1 (z v)) - sz F t L (chain F z v (n+1)) ≤
      loss t d v n * Ranks.hilbert F t L := by
  induction n generalizing v with
  | zero => simp [chain, loss]
  | succ n ih =>
    have hp := ih (v+1) (fun i hi hi' => hb i (by omega) (by omega))
    have h := step hf ht hz v n (hb v le_rfl (by omega))
    rw [loss_succ]
    refine (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp ht.le))).trans (le_of_eq ?_)
    ring

end Recurrence

/-- For a finite delay it suffices to bound the first single ideal
and the side spaces at positions strictly before the last letter. -/
theorem recurrence_of_prefix (hf : Ranks.Filtered F) (ht : 0 < t) (hz : ∀ n, z n ∈ F 1)
    (hs : (1 - 1/Prices.h t) * Ranks.hilbert F t L ≤ sz F t L (ideal F 1 (z 0)))
    (hb : ∀ v, v+1 < q → (1 - 1/Prices.H t v) * Ranks.hilbert F t L ≤
      sz F t L (side F z v ⊔ ideal F 1 (z (v+1))))
    (hq : 1 ≤ q) :
    (1 - Prices.η t q) * Ranks.hilbert F t L ≤ sz F t L (chain F z 0 q) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hp := Recurrence.deficit hf ht hz (fun v => 1/Prices.H t v) 0 n
    (fun v _ hv => hb v (by omega))
  simp only [Recurrence.loss, Nat.zero_add, mul_one_div] at hp
  rw [Prices.η, Nat.succ_sub_one]
  linarith only [hs, hp]

/-- The chain bound for arbitrary first-layer letters and any positive t. -/
theorem recurrence (hf : Ranks.Filtered F) (ht : 0 < t) (hz : ∀ n, z n ∈ F 1)
    (hs : ∀ v, (1 - 1/Prices.h t) * Ranks.hilbert F t L ≤ sz F t L (ideal F 1 (z v)))
    (hb : ∀ v, (1 - 1/Prices.H t v) * Ranks.hilbert F t L ≤
      sz F t L (side F z v ⊔ ideal F 1 (z (v+1))))
    (hq : 1 ≤ q) :
    (1 - Prices.η t q) * Ranks.hilbert F t L ≤ sz F t L (chain F z 0 q) :=
  recurrence_of_prefix hf ht hz (hs 0) (fun v _ => hb v) hq

end UnitDistance.Ihara.Eight
