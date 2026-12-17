module

public import UnitDistance.BinaryTower.Ratio
public import UnitDistance.BinaryTower.MapSeries

@[expose] public section

/-! Periodicity by conjugation. At six steps Frobenius on constants
is implemented on changes of solution by conjugation with the
unramified generator. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open PowerSeries Weights Finset
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

variable {R : Type*} [Ring R] {I : Type*} [Fintype I] {M A : Type*} [Field M]
    [Ring A] [Algebra M A] (b : Frame I R) (ι : R →+* A)
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L N : ℕ}
    {F K : Type*} [Field F] [Field K] [Algebra F K] (e : PowerSeries k →+* K)
    (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (v w : field F e x N →+* M)

theorem moved_point (τ : R →+* R) {d : ℕ} (h : ∀ i, x (i+d) = τ (x i)) :
    point e hN hx v d = Frame.pull (point e hN hx v 0) τ.toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro f
  apply congrArg v
  apply Subtype.ext
  change e (scalar (shiftLetters x d) f) = e (scalar x (f.comp τ.toAddMonoidHom))
  apply congrArg e
  ext n
  rw [scalar,scalar,coeff_mk,coeff_mk,show shiftLetters x d = τ ∘ x from funext h,
    ← map_pc]
  rfl

theorem moved_solution (τ : R →+* R) {d : ℕ} (h : ∀ i, x (i+d) = τ (x i))
    {u : A} (hu : ∀ r, u * ι (τ r) = ι r * u) :
    u * solution b ι e hN hx v d = solution b ι e hN hx v 0 * u := by
  rw [solution,moved_point e hN hx v τ h,Frame.natural,solution,Frame.pack,Frame.pack,
    mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_smul_comm,smul_mul_assoc]
  exact congrArg _ (hu (b.vec i))

theorem moved_ratio [CharP R 2] [CharP M 2] (g : Weights W x) (hl : W (L+1) = ⊥)
    (τ : R →+* R) {d : ℕ} (h : ∀ i, x (i+d) = τ (x i)) {u : A}
    (hu : ∀ r, u * ι (τ r) = ι r * u)
    (r : ℕ → A) (hr : ∀ j, solution b ι e hN hx v j * r j = solution b ι e hN hx w j) :
    u * r d = r 0 * u := by
  apply (solution_unit b ι e hN hx v g hl 0).mul_left_cancel
  rw [← mul_assoc,← mul_assoc,hr,← moved_solution b ι e hN hx v τ h hu,
    mul_assoc,hr,moved_solution b ι e hN hx w τ h hu]

theorem shift_eq {Φ : A →+* A} {r : ℕ → A} (h : ∀ j, r j = Φ (r (j+1))) (d : ℕ) :
    r 0 = Φ^[d] (r d) := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,← h n,← ih]

end
end UnitDistance.BinaryTower.Slope.Coordinates
