module

public import UnitDistance.BinaryTower.TenTail

@[expose] public section

/-! The quotient's first two augmentation layers control the full series
at t = 0.2091. The resulting tail is uniform in the finite stage. -/
namespace UnitDistance.BinaryTower.CoinFive
open GroupAugmentation Module
open TenGrowth (k layer Coeff letter evaluate)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Finset
open TenGrowth (layer_zero layer_add truncDim trunc_le trunc_succ)
variable {G Q : Type} [Group G] [Group Q] [Fintype G] [Fintype Q]

def T : ℝ := 2091/10000
def R : ℝ := 9600/2091

theorem pos : 0 < T := by norm_num [T]
theorem base_pos : 0 < R := by norm_num [R]
theorem ratio : R*T = 24/25 := by norm_num [R,T]
theorem radius : R*T < 1 := by rw [ratio]; norm_num

theorem layer_bound (h₁ : layer Q 1 ≤ 5) (h₂ : layer Q 2 ≤ 21) (i : ℕ) :
    (layer Q i : ℝ) ≤ 2 * R^i := by
  induction i using Nat.twoStepInduction with
  | zero =>
    have h : (layer Q 0 : ℝ) ≤ 1 := by exact_mod_cast layer_zero Q
    rw [pow_zero,mul_one]
    exact h.trans (by norm_num)
  | one =>
    have h : (layer Q 1 : ℝ) ≤ 5 := by exact_mod_cast h₁
    exact h.trans (by norm_num [R])
  | more i ih _ =>
    have hr := base_pos
    have hh : (layer Q (i+2) : ℝ) ≤ (layer Q i : ℝ)*21 := by
      exact_mod_cast (layer_add Q i 2).trans (Nat.mul_le_mul_left _ h₂)
    rw [pow_add,← mul_assoc]
    exact hh.trans (mul_le_mul ih (by norm_num [R]) (by norm_num) (by positivity))

theorem trunc_bound (h₁ : layer Q 1 ≤ 5) (h₂ : layer Q 2 ≤ 21) (n : ℕ) :
    (truncDim Q (n+1) : ℝ) ≤ 3 * R^n := by
  have hr := base_pos
  have h (i : ℕ) : (truncDim Q i : ℝ) ≤ R^i := by
    induction i with
    | zero =>
      rw [truncDim,power_zero,finrank_top,Nat.sub_self,Nat.cast_zero,pow_zero]
      exact zero_le_one
    | succ i ih =>
      rw [trunc_succ,Nat.cast_add,pow_succ]
      apply (add_le_add ih (layer_bound h₁ h₂ i)).trans
      have hh := pow_nonneg hr.le i
      unfold R at *
      linarith
  rw [trunc_succ,Nat.cast_add]
  exact (add_le_add (h n) (layer_bound h₁ h₂ n)).trans (by linarith)

theorem layer_upper (f : G →* Q) (hf : Function.Surjective f)
    (h₁ : layer Q 1 ≤ 5) (h₂ : layer Q 2 ≤ 21)
    {K : ℕ} (hk : Nat.card f.ker ≤ K) (n : ℕ) :
    (layer G n : ℝ) ≤ 3 * K * R^n := by
  have hn : layer G n ≤ truncDim G (n+1) := by rw [trunc_succ]; omega
  have h := (hn.trans (trunc_le f hf (n+1))).trans
    (Nat.mul_le_mul_right (truncDim Q (n+1)) hk)
  have hu : (layer G n : ℝ) ≤ K * (truncDim Q (n+1) : ℝ) := by exact_mod_cast h
  apply (hu.trans (mul_le_mul_of_nonneg_left (trunc_bound h₁ h₂ n)
    (Nat.cast_nonneg K))).trans
  rw [← mul_assoc,mul_comm (K : ℝ)]

def tail (G : Type) [Group G] (n M : ℕ) :=
  12*T * ∑ i ∈ range M, (layer G (n+i) : ℝ) * T^(n+i)

def limit (K n : ℕ) := 225 * (K : ℝ) * (R*T)^n

theorem deadline (K : ℕ) : ∃ n, limit K n < 1 := by
  have hc : 0 < 225 * (K : ℝ) + 1 := by positivity
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hc) radius
  refine ⟨n,?_⟩
  have ht := pos
  have hr := base_pos
  have hp : 0 ≤ (R*T)^n := by positivity
  have h := (lt_div_iff₀ hc).mp hn
  unfold limit
  linarith

theorem partial_sum (M : ℕ) : ∑ i ∈ range M, (R*T)^i ≤ 25 := by
  have h (n : ℕ) : (∑ i ∈ range n, (R*T)^i) + 25 * (R*T)^n = 25 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      rw [ratio] at ih ⊢
      linarith
  have ht := pos
  have hr := base_pos
  have hp : 0 ≤ (R*T)^M := by positivity
  linarith [h M]

theorem small_tail (f : G →* Q) (hf : Function.Surjective f)
    (h₁ : layer Q 1 ≤ 5) (h₂ : layer Q 2 ≤ 21)
    {K : ℕ} (hk : Nat.card f.ker ≤ K) (n M : ℕ) :
    tail G n M ≤ limit K n := by
  have ht := pos
  have hr := base_pos
  have hh (i : ℕ) : (layer G (n+i) : ℝ)*T^(n+i) ≤
      (3*(K:ℝ)*(R*T)^n)*(R*T)^i := by
    apply (mul_le_mul_of_nonneg_right (layer_upper f hf h₁ h₂ hk (n+i))
      (by positivity : 0 ≤ T^(n+i))).trans
    rw [mul_assoc (3*(K:ℝ)),← mul_pow,pow_add,← mul_assoc]
  unfold tail
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=range M) (fun i _ => hh i))
    (by positivity : 0 ≤ 12*T)).trans
  rw [← Finset.mul_sum]
  have hc : 12*T ≤ 3 := by norm_num [T]
  calc
    _ ≤ 3 * (3*(K:ℝ)*(R*T)^n * 25) :=
      mul_le_mul hc (mul_le_mul_of_nonneg_left (partial_sum M) (by positivity))
        (by positivity) (by norm_num)
    _ = limit K n := by unfold limit; ring

/-- A single cutoff works simultaneously for every finite group, every
normal subgroup of size at most (m+1)^m, and every truncation length. -/
theorem uniform (m : ℕ) :
    ∃ n : ℕ, ∀ (G : Type) [Group G] [Fintype G] (N : Subgroup G) [N.Normal],
      Nat.card N ≤ (m+1)^m → layer (G ⧸ N) 1 ≤ 5 → layer (G ⧸ N) 2 ≤ 21 →
      ∀ M, tail G n M < 1 := by
  obtain ⟨n,hn⟩ := deadline ((m+1)^m)
  refine ⟨n,?_⟩
  intro G _ _ N _ hk h₁ h₂ M
  let _ := Fintype.ofFinite (G ⧸ N)
  have hh : Nat.card (QuotientGroup.mk' N).ker ≤ (m+1)^m := by
    rw [QuotientGroup.ker_mk']
    exact hk
  exact lt_of_le_of_lt (small_tail (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    h₁ h₂ hh n M) hn


end
end UnitDistance.BinaryTower.CoinFive
