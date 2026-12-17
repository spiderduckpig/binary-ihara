module

public import UnitDistance.BinaryTower.FlowRange

@[expose] public section

/-!
# The transition series is a polynomial

The normalized series solves P = H · inflate(P') for its shifted
series P'. At large multiples of two the transition H vanishes by
the carry estimate. At the other weights take a derivative at the
least bit and use the two Taylor support bounds to gain a degree.
-/
namespace UnitDistance.BinaryTower.Slope
open PowerSeries Trace.Raw
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
variable {R : Type*} [Ring R] [CharP R 2] {W : ℕ → AddSubgroup R}
  {x : ℕ → R} {L : ℕ}

def stage (L n : ℕ) := n * (L*2^L)

theorem Weights.polynomial_step (g : Weights W x) (h0 : W 0 = ⊤) (hn : W (L+1) = ⊥)
    (n : ℕ) : ∀ b, stage L n < b → coeff b (transition x).val ∈ W n := by
  induction n with
  | zero => intro b _; rw [h0]; exact AddSubgroup.mem_top _
  | succ n ih =>
    intro b hb
    by_cases hd : 2^(L+1) ∣ b
    · rw [g.transition_vanish hn (by omega) hd]
      exact AddSubgroup.zero_mem _
    have ht : 0 < b := by omega
    obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd ht.ne'
    have hk : k ≤ L := by
      by_contra! he
      exact hd (dvd_mul_of_dvd_left (pow_dvd_pow 2 he) m)
    have hu : L*2^k ≤ L*2^L :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)
    rw [stage,Nat.succ_mul] at hb
    exact g.step (g.flow_range hn) (g.next.flow_range hn).inflate
      (transition_mul x) ih (by positivity : 0 < 2^k) ((bit_mul k m).mpr (Nat.odd_iff.mp hm))
      (by unfold stage; omega)

theorem Weights.polynomial (g : Weights W x) (h0 : W 0 = ⊤) (hn : W (L+1) = ⊥)
    {b : ℕ} (hb : stage L (L+1) < b) : coeff b (transition x).val = 0 := by
  have he := g.polynomial_step h0 hn _ _ hb
  rwa [hn,AddSubgroup.mem_bot] at he

theorem transition_first (x : ℕ → R) : coeff 1 (transition x).val = x 0 := by
  have h := congrArg (coeff 1) (transition_mul x)
  have hx : pc x 1 = x 0 := pc_power x 0
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,pc_coeff,hx] at h
  simpa [Finset.sum_range_succ,inflate,pc_coeff,pc_zero] using h

theorem Anchors.construction {C : Cut} (h : Anchors C x L) (g : Weights W x)
    (h0 : W 0 = ⊤) (hn : W (L+1) = ⊥) :
    ∃ H : (PowerSeries R)ˣ,
      H.val * inflate (series (advance x)).val = (series x).val ∧
      coeff 0 H.val = 1 ∧ coeff 1 H.val = x 0 ∧
      (∀ b, stage L (L+1) < b → coeff b H.val = 0) ∧
      (∀ a b, C.a*a+slack C (L+1) L L < C.b*b → value (series x) a b = 0) := by
  exact ⟨transition x,transition_mul x,transition_zero x,transition_first x,
    fun _ hb => g.polynomial h0 hn hb,fun _ _ hb => h.pole_bound g hn hb⟩

end
end UnitDistance.BinaryTower.Slope
