module

public import UnitDistance.Ihara.Eight.NestedEntry
public import UnitDistance.Ihara.Eight.Rows
public import UnitDistance.Ihara.Three.CoinSplit
public import UnitDistance.Ihara.Three.Inverse

@[expose] public section

/-!
# A scalar multiplier for an isolated row

The total weight is the upper edge of the right-hand interval plus
three times the left cap minus the width of the overlap. The scalar
sum retains exactly the terms strictly below both edges. On the right
the inverse sequence substitutes for the isolated operator modulo
earlier rows.
-/

namespace UnitDistance.Ihara.Eight.KernelSum
open Three Three.Operators
open MulOpposite PowerSeries Finset
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

variable {K B ι : Type} [Field K] [Ring B] [Algebra K B]
    {x : ℕ → B} {b k a m : ℕ}

def point (b k a m : ℕ) := b+3*2^k+3*2^a-2^(a+1-m)

def term (x : ℕ → B) (b k a m v : ℕ) : B :=
  if v < b+3*2^k ∧ point b k a m-v < 3*2^a then
    entry x (2^a) v (point b k a m-v) * unop (coeff (v-(b+2^k)) (P x).inv)
  else 0

def multiplier (x : ℕ → B) (b k a m : ℕ) := ∑ v ∈ range (point b k a m+1), term x b k a m v

theorem width_le (hk : a ≤ k) (m : ℕ) : 2^(a+1-m) ≤ 2*2^k := by
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem point_ge (b k a m : ℕ) : b+3*2^k ≤ point b k a m := by
  have := width_le (le_refl a) m
  unfold point
  omega

theorem term_range (hk : a ≤ k) {v : ℕ} (hv : v < b+3*2^k)
    (hu : point b k a m-v < 3*2^a) :
    b+2^k ≤ v ∧ v-(b+2^k) < 2*2^k := by
  have := width_le hk m
  unfold point at hu
  omega

theorem action {C : ℕ → ι → B} {R : Submodule K (ι → B)} {row : ι → B}
    (hr : RowStable R) (hk : a ≤ k)
    (hs : ∀ v u, 3*2^a ≤ u → entry x (2^a) v u = 0)
    (hh : ∀ u, b+3*2^k ≤ u → C u ∈ R)
    (hc : ∀ n, n < 2*2^k →
      C (b+2^k+n) - unop (coeff n (P x).inv) • row ∈ R)
    (ht : T x (2^a) C (point b k a m) ∈ R) :
    multiplier x b k a m • row ∈ R := by
  have he : T x (2^a) C (point b k a m) - multiplier x b k a m • row ∈ R := by
    rw [T_apply,multiplier,sum_smul,← sum_sub_distrib]
    apply Submodule.sum_mem
    intro v _
    by_cases hu : 3*2^a ≤ point b k a m-v
    · rw [hs v _ hu,zero_smul,term,ite_eq_right (by omega),zero_smul,sub_self]
      exact R.zero_mem
    by_cases hv : v < b+3*2^k
    · obtain ⟨hl,hn⟩ := term_range hk hv (lt_of_not_ge hu)
      have h := hc _ hn
      rw [Nat.add_sub_of_le hl] at h
      rw [term,ite_eq_left (And.intro hv (lt_of_not_ge hu)),mul_smul,← smul_sub]
      exact hr _ _ h
    rw [term,ite_eq_right (by omega),zero_smul,sub_zero]
    exact hr _ _ (hh _ (le_of_not_gt hv))
  have h := R.sub_mem ht he
  rwa [sub_sub_cancel] at h

end
end UnitDistance.Ihara.Eight.KernelSum
