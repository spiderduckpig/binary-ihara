module

public import UnitDistance.BinaryTower.PairedGeneration
public import UnitDistance.BinaryTower.SixSign
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! An explicit uniform bound for the extra rows of a dimension
quotient, under a bound on the number of conjugates. -/
namespace UnitDistance.BinaryTower.SixGrowth
open GroupAugmentation Involutions Filter Finset
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

variable {G A : Type} [Group G] [Group A] [Fintype G]

def T : ℝ := (t6:ℝ)
theorem value : T = 163/1000 := by norm_num [T,t6]
theorem pos : 0 < T := by rw [value]; norm_num
theorem radius : 6*T < 1 := by rw [value]; norm_num

def tail (G : Type) [Group G] (n M : ℕ) :=
  12*T * ∑ i ∈ range M, (layer G (n+i) : ℝ) * T^(n+i)

def limit (m n : ℕ) := 200 * ((m:ℝ)+1)^m * (6*T)^n

theorem deadline (m : ℕ) : ∃ n, limit m n < 1 := by
  have hp := pos
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) radius).const_mul
    (200*((m:ℝ)+1)^m)
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds zero_lt_one)).exists

theorem partial_sum (M : ℕ) : ∑ i ∈ range M, (6*T)^i ≤ 50 := by
  have ht := pos
  have h := hasSum_geometric_of_lt_one (by positivity) radius
  apply (h.summable.sum_le_tsum (range M) (fun i _ => by positivity)).trans
  rw [h.tsum_eq,value]
  norm_num

theorem small_tail (f : G →* A) (j : A) (hf : Function.Injective f)
    (hj : j*j=1) (hn : ∀ g, ∃ y, f y = j*f g*j) (p : Pairs f j)
    {m : ℕ} (hm : (orbit f j).card ≤ m) (n M : ℕ) :
    tail G n M ≤ limit m n := by
  have ht := pos
  let a := ((m:ℝ)+1)^m
  have hh (i : ℕ) :
      (layer G (n+i) : ℝ)*T^(n+i) ≤ (2*a*(6*T)^n)*(6*T)^i := by
    have hu : (layer G (n+i) : ℝ) ≤ 2*a*6^(n+i) := by
      unfold a
      exact_mod_cast orbit_upper f j hf hj hn p hm (n+i)
    apply (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ T^(n+i))).trans
    rw [mul_assoc (2*a),← mul_pow,pow_add,← mul_assoc (2*a)]
  unfold tail
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=range M) (fun i _ => hh i))
    (by positivity : 0 ≤ 12*T)).trans
  rw [← Finset.mul_sum]
  have hc : 12*T ≤ 2 := by rw [value]; norm_num
  calc
    _ ≤ 2 * (2*a*(6*T)^n * 50) := by
      have h := partial_sum M
      have ha : 0 < a := by unfold a; positivity
      gcongr
    _ = limit m n := by unfold limit a; ring

end
end UnitDistance.BinaryTower.SixGrowth
