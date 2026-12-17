module

public import UnitDistance.BinaryTower.EisensteinPole

@[expose] public section

/-! All linear coordinates are successive Frobenius powers of a
single coordinate. This gives the full vector of translations. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open PowerSeries Weights
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

variable {R : Type*} [Ring R] [CharP R 2] {W : ℕ → AddSubgroup R}
    {x y : ℕ → R} {f l : R →+ k} {N : ℕ}

theorem same_scalar (g : Weights W x) (g' : Weights W y) (hf : kills W f 2) (hl : kills W l 2)
    (h0 : f 1=l 1) (h : ∀ i, f (x i) = l (y i)) : scalar x f = scalar y l := by
  ext b
  rw [scalar,scalar,coeff_mk,coeff_mk]
  induction b using Nat.strong_induction_on generalizing x y with
  | h b ih =>
    by_cases hb : b=0
    · rw [hb,pc_zero,pc_zero,h0]
    by_cases he : b=1
    · rw [he,show pc x 1=x 0 from pc_power x 0,show pc y 1=y 0 from pc_power y 0,h]
    rcases Nat.mod_two_eq_zero_or_one b with hu|hu
    · obtain ⟨i,rfl⟩ : ∃ i, b=2*i := ⟨b/2,by omega⟩
      have hx := hf _ (g.anti (by unfold extra; omega) (g.scale i).1)
      have hy := hl _ (g'.anti (by unfold extra; omega) (g'.scale i).1)
      rw [map_sub,sub_eq_zero] at hx hy
      rw [hx,hy]
      exact ih i (by omega) g.next g'.next (fun i => h (i+1))
    have hz : 2 ≤ ones b := by
      have hh := ones_pos (show 0 < b/2 by omega)
      rw [ones_step b,hu]
      omega
    rw [hf _ (g.anti hz (g.both b).1),hl _ (g'.anti hz (g'.both b).1)]

structure Dual (W : ℕ → AddSubgroup R) (x : ℕ → R) (N : ℕ) (f : ℕ → R →+ k) : Prop where
  kills : ∀ i < N, Coordinates.kills W (f i) 2
  zero : ∀ i < N, f i 1 = 0
  letters : ∀ i < N, ∀ j, f i (x j) = if j%N=i then 1 else 0

theorem successors (g : Weights W x) {f : ℕ → R →+ k} (h : Dual W x N f)
    {i : ℕ} (hi : i < N) :
    scalar x (f i) = (scalar x (f 0))^(2^i) := by
  have hp : 0 < N := by omega
  have hx : scalar (shiftLetters x i) (f i) = scalar x (f 0) := by
    apply same_scalar (g.shifted i) g (h.kills i hi) (h.kills 0 hp)
      ((h.zero i hi).trans (h.zero 0 hp).symm)
    intro j
    rw [shiftLetters,h.letters _ hi,h.letters _ hp,Nat.add_mod, Nat.mod_eq_of_lt hi]
    have hj := Nat.mod_lt j hp
    by_cases he : j%N+i < N
    · rw [Nat.mod_eq_of_lt he]; simp
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : j%N+i-N < N),
      ite_eq_right (by omega),ite_eq_right (by omega)]
  rw [← hx]
  suffices ∀ j ≤ i, scalar x (f i) = scalar (shiftLetters x j) (f i) ^ (2^j) from
    this i le_rfl
  intro j hj
  induction j with
  | zero => simp [show shiftLetters x 0=x from rfl]
  | succ j ih =>
    have he := first_step (g.shifted j) (h.kills i hi)
    have ht : advance (shiftLetters x j) = shiftLetters x (j+1) := by
      funext k; simp only [advance,shiftLetters]; congr 1; omega
    rw [show shiftLetters x j 0=x j by simp [shiftLetters],h.letters _ hi,
      Nat.mod_eq_of_lt (by omega : j<N),ite_eq_right (by omega : j≠i),map_zero,
      zero_mul,sub_eq_zero,ht] at he
    rw [ih (by omega),he,← pow_mul,← pow_succ']

end
end UnitDistance.BinaryTower.Slope.Coordinates
