module

public import UnitDistance.BinaryTower.Point

@[expose] public section

/-! Assemble the scalar recurrence as a multiplicative equation in a
possibly noncommutative algebra. The endomorphism on coefficients is
Frobenius, and leaves the copy of the original binary algebra fixed. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open PowerSeries Weights Finset IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable {R : Type*} [Ring R] {I : Type*} [Fintype I] {M A : Type*} [Field M]
    [Ring A] [Algebra M A]
    (b : Frame I R) (ι : R →+* A) (Φ : A →+* A)

def Squares : Prop := ∀ (u : M) (r : R), Φ (u • ι r) = u^2 • ι r

theorem transform (hΦ : Squares (M:=M) ι Φ) (p : (R →+ k) →+ M) (r : R) :
    ι r * Φ (b.pack p ι.toAddMonoidHom) =
      ∑ i, p (left (b.read i) r)^2 • ι (b.vec i) := by
  have hh : Φ (ι r) = ι r := by simpa using hΦ 1 r
  conv => lhs; lhs; rw [← hh]
  rw [← map_mul,← Frame.push_left,Frame.pack,map_sum]
  apply sum_congr rfl
  intro i _
  exact hΦ _ _

theorem pack_step (hΦ : Squares (M:=M) ι Φ) (q p : (R →+ k) →+ M)
    {D : ℕ} (c : ℕ → R) (s : M) (h : ∀ f, q f =
      ∑ i ∈ range (D+1), s^i * p (left f (c i))^2) :
    b.pack q ι.toAddMonoidHom =
      (∑ i ∈ range (D+1), s^i • ι (c i)) * Φ (b.pack p ι.toAddMonoidHom) := by
  conv => lhs; rw [Frame.pack]
  simp only [h,sum_smul]
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [smul_mul_assoc,transform b ι Φ hΦ,smul_sum]
  apply sum_congr rfl
  intro j _
  exact mul_smul _ _ _

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
    (e : PowerSeries k →+* K) {W : ℕ → AddSubgroup R} {x : ℕ → R} {L N : ℕ}
    (hN : 0 < N) (hx : ∀ i, x (i+N) = x i) (v : field F e x N →+* M)

def solution (j : ℕ) := b.pack (point e hN hx v j) ι.toAddMonoidHom

def factor (ι : R →+* A) (s : M) (x : ℕ → R) (L j : ℕ) : A :=
  ∑ i ∈ range (stage L (L+1)+1), s^i • ι (coeff i (transition (shiftLetters x j)).val)

theorem solution_period (j : ℕ) :
    solution b ι e hN hx v (j+N) = solution b ι e hN hx v j := by
  unfold solution; rw [point_period]

theorem solution_eq [CharP R 2] (hΦ : Squares (M:=M) ι Φ)
    (hX : e X ∈ (⊥ : IntermediateField F K)) (h₀ : W 0 = ⊤)
    (hl : W (L+1) = ⊥) (g : Weights W x) (j : ℕ) :
    solution b ι e hN hx v j = factor ι (v (param F e x N hX)) x L j *
      Φ (solution b ι e hN hx v (j+1)) :=
  pack_step b ι Φ hΦ _ _ _ _ (point_eq e hN hx v hX h₀ hl g j)

end
end UnitDistance.BinaryTower.Slope.Coordinates
