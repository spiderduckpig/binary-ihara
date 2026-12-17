module

public import UnitDistance.Ihara.Eight.Data
public import UnitDistance.Ihara.Three.Size

@[expose] public section

/-!
# Filtration bounds for the iterated brackets

At each position the side space contains the square ideal, even when
there are no earlier letters. Each bracket increases the degree by one.
-/

namespace UnitDistance.Ihara.Eight.Recurrence
open Three
set_option autoImplicit false

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
    {F : Flag K B} {z : ℕ → B}

theorem iter_mem (hf : Ranks.Filtered F) (hz : ∀ n, z n ∈ F 1) (v m : ℕ) :
    iter z v m ∈ F (m+2) := by
  induction m generalizing v with
  | zero =>
    rw [iter, sq]
    have h := hf.mul (hz v) (hz v)
    exact h
  | succ m ih =>
    rw [iter, bracket]
    have h := hf.mul (hz v) (ih (v-1))
    rw [show 1+(m+2) = m+1+2 by omega] at h
    have h' := hf.mul (ih (v-1)) (hz v)
    exact Submodule.sub_mem _ h h'

theorem iter_le_side (F : Flag K B) (z : ℕ → B) {v m : ℕ} (hm : m ≤ min v 3) :
    ideal F (m+2) (iter z v m) ≤ side F z v :=
  le_iSup_of_le m (le_iSup_of_le hm le_rfl)

theorem valid_side (hf : Ranks.Filtered F) (hz : ∀ n, z n ∈ F 1) (v : ℕ) :
    Valid F (side F z v) := by
  have ht : side F z v ≤ F := by
    unfold side
    exact iSup_le fun m => iSup_le fun _ => (valid_ideal hf (iter_mem hf hz v m)).le
  have h₀ := valid_ideal hf (iter_mem hf hz v 0)
  have h₁ := iter_le_side F z (Nat.zero_le (min v 3))
  exact fun n => ⟨(h₀ n).1.trans (h₁ n), ht n⟩

theorem valid_chain (hf : Ranks.Filtered F) (hz : ∀ n, z n ∈ F 1) (v q : ℕ) :
    Valid F (chain F z v q) := by
  induction q generalizing v with
  | zero => exact valid_self hf
  | succ q ih =>
    cases q with
    | zero => exact valid_ideal hf (hz v)
    | succ q =>
      rw [chain]
      exact ((ih (v+1)).sup (valid_side hf hz v)).right hf (hz v)

/-- Every nonempty chain is contained in its first letter ideal. -/
theorem chain_le_ideal (hf : Ranks.Filtered F) (hz : ∀ n, z n ∈ F 1) (v q : ℕ) :
    chain F z v (q+1) ≤ ideal F 1 (z v) := by
  cases q with
  | zero => exact le_rfl
  | succ q =>
    rw [chain]
    exact right_mono F 1 (z v) ((valid_chain hf hz (v+1) (q+1)).sup (valid_side hf hz v)).le

end UnitDistance.Ihara.Eight.Recurrence
