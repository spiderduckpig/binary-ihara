module

public import UnitDistance.BinaryTower.Diagonal
public import UnitDistance.BinaryTower.CyclicCost

@[expose] public section

/-! Exact convolution for a filtration that has terminated. The sums stop
at twice the common cutoff to retain all cross terms. -/
namespace UnitDistance.BinaryTower.Induce
open GroupAugmentation Module Finset
open TenGrowth (k layer)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

open SixGrowth (weighted weight_step weight_add advance_mass seen cost hilbert)
variable (P : Plan)
theorem delay (r : ℕ → ℝ) (hr : r 0 = 0) (M i : ℕ) :
    weighted P (M+i) (fun n => r (n-i)) = (P.t:ℝ)^i * weighted P M r := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc,advance_mass, pow_succ',mul_assoc,← ih]
    · simp only [Nat.add_sub_add_right]
    · simpa using hr

theorem terminate (r : ℕ → ℝ) (M : ℕ) (hr : ∀ n ≥ M, r (n+1) = r n) (N : ℕ) (hn : M ≤ N) :
    weighted P N r = weighted P M r := by
  induction N, hn using Nat.le_induction with
  | base => rfl
  | succ n h ih => rw [weight_step,hr n h,sub_self,mul_zero,add_zero,ih]

theorem scale_sum (M : ℕ) (c : ℕ → ℝ) (r : ℕ → ℕ → ℝ) (I : Finset ℕ) :
    weighted P M (fun n => ∑ i ∈ I, c i * r i n) =
      ∑ i ∈ I, c i * weighted P M (r i) := by
  induction I using Finset.induction_on with
  | empty => simp [weighted]
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    rw [weight_add,ih]
    congr 1
    unfold weighted
    have he : ∑ n ∈ range M, (P.t:ℝ)^n*(c i * r i n) =
        c i * ∑ n ∈ range M, (P.t:ℝ)^n*r i n := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun n _ => by ring
    rw [he]; ring

variable {U G : Type} [Group U] [Group G] [Fintype G] {d : ℕ}

theorem zero_seen (L : Submodule k (Vec d G)) : seen (rows d G) L 0 = 0 := by
  have hz : rows d G 0 = ⊤ := by ext; simp [rows]
  have h := SixGrowth.seen_rank (rows d G) L 0
  rw [hz,inf_top_eq] at h
  linarith only [h]

theorem fixed_seen (L : Submodule k (Vec d G)) (hg : IsPGroup 2 G)
    (n : ℕ) (hn : Nat.card G ≤ n) :
    seen (rows d G) L n = finrank k L := by
  have hz : rows d G n = ⊥ := by
    apply bot_unique
    intro x hx
    change x = 0
    funext j
    have h : x j ∈ power k G n := hx j trivial
    rw [show power k G n = ⊥ from power_eq_bot_of_card_le G 2 hg n hn] at h
    exact h
  have h := SixGrowth.seen_rank (rows d G) L n
  rw [hz,inf_bot_eq,finrank_bot,Nat.cast_zero,add_zero] at h
  exact h

theorem convolve (U : Type) [Group U] (L : Submodule k (Vec d G))
    (hg : IsPGroup 2 G) (M : ℕ) (hm : Nat.card G ≤ M) :
    weighted P (M+M) (fun n =>
      ∑ i ∈ range M, (layer U i:ℝ)*seen (rows d G) L (n-i)) =
      hilbert P U M * cost P (rows d G) L M := by
  let r := seen (rows d G) L
  rw [scale_sum P _ (fun i => (layer U i : ℝ)) (fun i n => r (n-i)),
    hilbert,Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  have hr (n : ℕ) (hn : M+i ≤ n) : r (n+1-i) = r (n-i) := by
    unfold r
    rw [fixed_seen L hg _ (by omega),fixed_seen L hg _ (by omega)]
  have hs := terminate P (fun n => r (n-i)) (M+i) hr (M+M) (by omega)
  rw [hs,delay P r (zero_seen L),← mul_assoc]
  rfl

end
end UnitDistance.BinaryTower.Induce
