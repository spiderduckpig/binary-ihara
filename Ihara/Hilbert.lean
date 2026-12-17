module

public import Ihara.Cocycle
public import Ihara.Weights
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Weighted local and identity estimates

No analytic limit is needed. The dimensions stabilize by the cardinality of
the group. The weighted inequality remains valid for non-injective local maps.
-/

namespace Ihara

open Module Finset
noncomputable section
set_option autoImplicit false

variable (k : Type*) [Field k] (P : Type*) [Group P] [Fintype P]

theorem low_fixed (n : ℕ) (h : Fintype.card P ≤ n) : low k P (n+1) = low k P n := by
  have key (i : ℕ) : low k P (i+1) = low k P i ∨ i + 1 ≤ dim k P (i+1) := by
    induction i with
    | zero => exact Or.inr (by simp)
    | succ i ih =>
      rcases ih with e | hd
      · left
        ext v
        change v ∈ level (shift k P) (i+1+1) ↔ v ∈ level (shift k P) (i+1)
        rw [mem_step (shift k P) (i+1), mem_step (shift k P) i]
        exact forall_congr' fun g => by rw [show level (shift k P) (i+1) =
          level (shift k P) i from e]
      · by_cases he : dim k P (i+1) = dim k P (i+1+1)
        · exact Or.inl (Submodule.eq_of_le_of_finrank_eq (level_mono _ (Nat.le_succ _)) he).symm
        · have : dim k P (i+1) ≤ dim k P (i+1+1) := dim_mono k P (Nat.le_succ (i+1))
          right
          omega
  rcases key n with e | he
  · exact e
  · have hr : dim k P (n+1) ≤ Fintype.card P := by
      have hl := Submodule.finrank_mono (le_top : low k P (n+1) ≤ ⊤)
      rw [finrank_top, finrank_pi_fintype] at hl
      simpa [dim] using hl
    omega

theorem jump_end (i : ℕ) (h : Fintype.card P ≤ i) : jump k P i = 0 := by
  have hdim : dim k P (i + 1) = dim k P i :=
    congrArg (fun U : Submodule k (P → k) => finrank k U) (low_fixed k P i h)
  rw [jump,hdim,Nat.sub_self]

def hilbert (t : ℚ) : ℚ := ∑ i ∈ range (Fintype.card P), (jump k P i : ℚ) * t^i

theorem hilbert_cut (t : ℚ) (m : ℕ) (hm : Fintype.card P ≤ m) :
    (∑ i ∈ range m, (jump k P i : ℚ) * t^i) = hilbert k P t := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [sum_range_succ, jump_end k P m hm, Nat.cast_zero, zero_mul, add_zero, ih]

theorem hilbert_pos {t : ℚ} (ht : 0 < t) : 0 < hilbert k P t := by
  unfold hilbert
  apply Finset.sum_pos'
  · intro i _
    positivity
  · exact ⟨0, mem_range.mpr Fintype.card_pos, by simp⟩

theorem hilbert_tail (t : ℚ) (m : ℕ) (hm : Fintype.card P ≤ m) :
    (∑ i ∈ range m, (jump k P (i+1) : ℚ) * t^i) * t = hilbert k P t - 1 := by
  have h := hilbert_cut k P t (m+1) (by omega)
  rw [sum_range_succ'] at h
  simp only [jump_zero, Nat.cast_one, pow_zero, one_mul, pow_succ, ← mul_assoc, ← sum_mul] at h
  exact eq_sub_of_add_eq h

def dims (n : ℕ) : ℚ := dim k P n

theorem dims_stable (m : ℕ) (hm : Fintype.card P ≤ m) : Stable (dims k P) m := by
  intro n hn
  exact congrArg (fun U : Submodule k (P → k) => (finrank k U : ℚ)) (low_fixed k P n (hm.trans hn))

theorem mass_dims (t : ℚ) (m : ℕ) (hm : Fintype.card P ≤ m) :
    mass t m (dims k P) = t * hilbert k P t := by
  rw [← hilbert_cut k P t m hm]
  clear hm
  induction m with
  | zero => simp [mass,dims]
  | succ m ih =>
    rw [mass_step, ih, sum_range_succ]
    have e : dims k P (m+1) - dims k P m = (jump k P m : ℚ) := by
      unfold dims
      rw [dim_step, Nat.cast_add, add_sub_cancel_right]
    rw [e, pow_succ]
    ring

variable {P} {G : Type*} [Group G] [Fintype G]

def counts (f : P →* G) (n : ℕ) : ℚ := z k f n

theorem counts_stable (f : P →* G) (m : ℕ) (hm : Fintype.card G ≤ m) :
    Stable (counts k f) m := by
  intro n hn
  have h : cocycles k f (n+1) = cocycles k f n := by
    ext v
    change ((∀ a, v a ∈ low k G (n+1)) ∧ _) ↔ ((∀ a, v a ∈ low k G n) ∧ _)
    rw [low_fixed k G n (hm.trans hn)]
  exact congrArg (fun U : Submodule k (P → G → k) => (finrank k U : ℚ)) h

theorem mass_identity (t : ℚ) (m : ℕ) (hm : Fintype.card G ≤ m) :
    mass t m (counts k (MonoidHom.id G)) = hilbert k G t - 1 := by
  rw [← hilbert_cut k G t (m+1) (by omega)]
  clear hm
  induction m with
  | zero => simp [mass,counts,z_zero]
  | succ m ih =>
    rw [mass_step, ih, sum_range_succ _ (m+1)]
    have hj : counts k (MonoidHom.id G) (m+1) - counts k (MonoidHom.id G) m =
        (jump k G (m+1) : ℚ) := by
      have e : z k (MonoidHom.id G) (m+1) = jump k G (m+1) + z k (MonoidHom.id G) m := by
        have h₁ := identity_count k (G := G) m
        have h₂ := identity_count k (G := G) (m+1)
        have h₃ := dim_step k G (m+1)
        omega
      unfold counts
      rw [e,Nat.cast_add,add_sub_cancel_right]
    rw [hj]
    ring

/-- A common cutoff works even when an individual local map has a kernel. -/
theorem local_extend (f : P →* G) (m n : ℕ) (hp : Fintype.card P ≤ m) :
    ∑ i ∈ range m, (jump k P (i+1) : ℚ) * dims k G (n-i) ≤
      ∑ i ∈ range m, (jump k P i : ℚ) * counts k f (n-i) := by
  have h := local_bound k f n
  have he (u v : ℕ → ℕ) (hu : ∀ i ≥ m, u i = 0) (hv : v 0 = 0) :
      ∑ i ∈ range m, u i * v (n-i) = ∑ i ∈ range n, u i * v (n-i) := by
    rcases le_total m n with hl | hl
    · apply sum_subset (range_mono hl)
      intro i _ hi
      rw [hu i (by simp at hi; omega), zero_mul]
    · symm
      apply sum_subset (range_mono hl)
      intro i _ hi
      rw [show n-i = 0 by simp at hi; omega, hv, mul_zero]
  rw [← he (fun i => jump k P (i+1)) (dim k G)
        (fun i hi => jump_end k P (i+1) (by omega)) (dim_zero k G),
      ← he (jump k P) (z k f) (fun i hi => jump_end k P i (by omega)) (z_zero k f)] at h
  unfold dims counts
  exact_mod_cast h

theorem local_estimate (f : P →* G) {t : ℚ} (ht : 0 < t) (ht' : t < 1)
    (m : ℕ) (hp : Fintype.card P ≤ m) (hg : Fintype.card G ≤ m) :
    hilbert k G t * (1 - 1 / hilbert k P t) ≤ mass t m (counts k f) := by
  have h := mass_mono ht ht' (m+m) (fun n => local_extend k f m n hp)
  rw [mass_convolution t m (dims k G) (by simp [dims]) (dims_stable k G m hg)
        (fun i => (jump k P (i+1) : ℚ)),
      mass_convolution t m (counts k f) (by simp [counts,z_zero]) (counts_stable k f m hg)
        (fun i => (jump k P i : ℚ)), mass_dims k G t m hg, ← mul_assoc, hilbert_tail k P t m hp,
      hilbert_cut k P t m hp] at h
  have ha := hilbert_pos k P ht
  apply le_of_mul_le_mul_left _ ha
  calc
    _ = (hilbert k P t - 1) * hilbert k G t := by field_simp
    _ ≤ _ := h

end
end Ihara
