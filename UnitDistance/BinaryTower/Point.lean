module

public import UnitDistance.BinaryTower.Frame

@[expose] public section

/-! The polynomial Frobenius equation holds over the finite separable
coordinate field, hence after every embedding of that field. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open PowerSeries Weights Finset IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    (e : PowerSeries k →+* K) {R : Type*} [Ring R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L N : ℕ}
    (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)

def readAt (j : ℕ) : (R →+ k) →+ field F e x N where
  toFun f := ⟨e (scalar (shiftLetters x j) f),belongs e hN hx j f⟩
  map_zero' := by
    apply Subtype.ext
    change e (scalar (shiftLetters x j) 0) = 0
    rw [show scalar (shiftLetters x j) 0 = 0 by ext; simp [scalar],map_zero]
  map_add' f l := by
    apply Subtype.ext
    change e (scalar (shiftLetters x j) (f+l)) = e (scalar (shiftLetters x j) f) + e (scalar (shiftLetters x j) l)
    rw [← map_add]
    apply congrArg e
    ext n
    simp [scalar]

variable {F} {M : Type*} [Field M] (v : field F e x N →+* M)

def point (j : ℕ) : (R →+ k) →+ M :=
  v.toAddMonoidHom.comp (readAt F e hN hx j)

theorem point_zero (f : R →+ k) :
    point e hN hx v 0 f = v (coord F e hN hx f) := rfl

theorem point_period (j : ℕ) :
    point e hN hx v (j+N) = point e hN hx v j := by
  apply AddMonoidHom.ext
  intro f
  have he : shiftLetters x (j+N) = shiftLetters x j := by
    funext i; simp only [shiftLetters,← Nat.add_assoc,hx]
  apply congrArg v
  apply Subtype.ext
  change e (scalar (shiftLetters x (j+N)) f) = e (scalar (shiftLetters x j) f)
  rw [he]

theorem point_eq [CharP R 2] (hX : e X ∈ (⊥ : IntermediateField F K)) (h₀ : W 0 = ⊤)
    (hl : W (L+1) = ⊥) (g : Weights W x) (j : ℕ) (f : R →+ k) :
    point e hN hx v j f = ∑ i ∈ range (stage L (L+1)+1), v (param F e x N hX)^i *
      point e hN hx v (j+1) (left f (coeff i (transition (shiftLetters x j)).val)) ^ 2 := by
  let y := shiftLetters x j
  have he : advance y = shiftLetters x (j+1) := by
    funext i; simp only [y,advance,shiftLetters]; congr 1; omega
  have hu : readAt F e hN hx j f =
      ∑ i ∈ range (stage L (L+1)+1), param F e x N hX ^ i *
        readAt F e hN hx (j+1) (left f (coeff i (transition y).val)) ^ 2 := by
    apply Subtype.ext
    change e (scalar y f) = (field F e x N).val _
    rw [finite_sum y f (fun i hi => (g.shifted j).polynomial h₀ hl hi),
      map_sum,map_sum]
    apply sum_congr rfl
    intro i _
    rw [part,he,map_mul,map_pow,map_pow,map_mul,map_pow,map_pow]
    rfl
  have hh := congrArg v hu
  rw [map_sum] at hh
  simp only [map_mul,map_pow] at hh
  exact hh

end
end UnitDistance.BinaryTower.Slope.Coordinates
