module

public import UnitDistance.BinaryTower.RationalPlace

@[expose] public section

/-! The additive polynomial in the first quotient can be read
directly from the even and odd coefficient identities. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open PowerSeries Weights
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
variable {R : Type*} [Ring R] [CharP R 2] {x : ℕ → R}
    {W : ℕ → AddSubgroup R} {f : R →+ k}

theorem first_step (g : Weights W x) (h : kills W f 2) :
    scalar x f - (scalar (advance x) f)^2 = PowerSeries.C (f (x 0)) * X := by
  ext b
  rw [map_sub,scalar_inflate,scalar,coeff_mk,← map_sub,coeff_C_mul,coeff_X]
  by_cases hb : b=1
  · rw [hb,inflate_odd _ (by decide),sub_zero,show pc x 1=x 0 from pc_power x 0]
    simp
  rw [ite_eq_right hb,mul_zero]
  apply h
  rcases Nat.mod_two_eq_zero_or_one b with he|he
  · obtain ⟨i,rfl⟩ : ∃ i, b=2*i := ⟨b/2,by omega⟩
    rw [inflate_even,pc_coeff]
    exact g.anti (by unfold extra; omega) (g.scale i).1
  · have hu : 2 ≤ ones b := by
      have hh := ones_pos (show 0 < b/2 by omega)
      rw [ones_step b,he]
      omega
    rw [inflate_odd _ he,sub_zero]
    exact g.anti hu (g.both b).1

theorem first_period {N : ℕ} (g : Weights W x) (h : kills W f 2)
    (hc : ∀ j < N, f (x j) = if j=0 then 1 else 0) (hN : 0 < N)
    (hx : ∀ j, x (j+N) = x j) :
    scalar x f - (scalar x f)^(2^N) = X := by
  let a (i : ℕ) := scalar (shiftLetters x i) f
  have step (i : ℕ) (hi : i < N) : a i - a (i+1)^2 = if i=0 then X else 0 := by
    have he := first_step (g.shifted i) h
    have ht : advance (shiftLetters x i) = shiftLetters x (i+1) := by
      funext j; simp only [advance,shiftLetters]; congr 1; omega
    rw [ht,show shiftLetters x i 0=x i by simp [shiftLetters],hc i hi] at he
    unfold a
    split <;> rename_i hi0 <;> simpa only [hi0,↓reduceIte,map_zero,map_one,
      one_mul,zero_mul] using he
  have ht (j : ℕ) (hj : j+1 ≤ N) : a 0 - a (j+1)^(2^(j+1)) = X := by
    induction j with
    | zero => simpa using step 0 hN
    | succ j ih =>
      have hh := step (j+1) hj
      rw [ite_eq_right (by omega : j+1 ≠ 0),sub_eq_zero] at hh
      have hu := ih (by omega)
      rw [hh,← pow_mul,← pow_succ'] at hu
      exact hu
  have hh := ht (N-1) (by omega)
  rw [Nat.sub_add_cancel hN] at hh
  have ha : a N = scalar x f := by unfold a; rw [show shiftLetters x N=x from funext hx]
  rw [ha] at hh
  exact hh

end
end UnitDistance.BinaryTower.Slope.Coordinates
