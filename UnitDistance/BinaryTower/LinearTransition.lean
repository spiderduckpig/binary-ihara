module

public import UnitDistance.BinaryTower.Polynomial

@[expose] public section

/-! The transition has exactly one term of degree one in the letters.
This identifies the additive equation on the first quotient. -/
namespace UnitDistance.BinaryTower.Slope
open PowerSeries Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

variable {R : Type*} [Ring R] [CharP R 2] {x : ℕ → R} {W : ℕ → AddSubgroup R}

theorem Weights.transition_high (g : Weights W x) (n : ℕ) (hn : 1 < n) :
    coeff n (transition x).val ∈ W 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ho : n%2=1
    · have hd : 2 ≤ ones n := by
        have hh := ones_pos (show 0 < n/2 by omega)
        rw [ones_step n,ho]
        omega
      have hp := g.anti hd (g.both n).1
      have he := congrArg (coeff n) (transition_mul x)
      rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        sum_range_succ,Nat.sub_self,
        show coeff 0 (inflate (series (advance x)).val) = 1 by
          rw [inflate,coeff_mk];simp [pc_coeff,pc_zero],
        mul_one,pc_coeff] at he
      rw [← he] at hp
      have hm : ∀ a b : R, a+b ∈ W 2 → a ∈ W 2 → b ∈ W 2 :=
        fun a b hab ha => by simpa only [add_sub_cancel_left] using (W 2).sub_mem hab ha
      apply hm _ _ hp
      apply AddSubgroup.sum_mem
      intro i hi
      have := mem_range.mp hi
      by_cases h : (n-i)%2=1
      · rw [inflate_odd _ h,mul_zero]
        exact (W _).zero_mem
      have hs : coeff i (transition x).val ∈ W 1 := by
        by_cases ht : i=1
        · rw [ht,transition_first]
          exact g.letters _
        exact g.anti (by decide : 1 ≤ 2) (ih _ this (by omega))
      obtain ⟨k,hk,hkn⟩ : ∃ k, 0 < k ∧ n-i=2*k := ⟨(n-i)/2,by omega,by omega⟩
      rw [hkn,inflate_even,pc_coeff]
      exact g.mul hs (g.anti (ones_pos hk) (g.next.both k).1)
    · obtain ⟨k,hk,rfl⟩ : ∃ k, 0 < k ∧ n=2*k := ⟨n/2,by omega,by omega⟩
      exact g.anti (by unfold extra; omega) (g.transition_even k hk)

end
end UnitDistance.BinaryTower.Slope
