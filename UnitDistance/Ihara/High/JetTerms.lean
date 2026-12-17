module

public import UnitDistance.BinaryTower.JetTerms
public import UnitDistance.Ihara.High.Anchors

@[expose] public section

/-!
# Taylor coefficients at a high cut

The fourth equation forces a divisibility threshold of order `L+2`.
It enters the width through the additive slack only. The transition
polynomial still has filtration cutoff `L+1`.
-/
namespace UnitDistance.Ihara.High
open UnitDistance.BinaryTower.Slope (series value Weights)
open UnitDistance.BinaryTower.Slope.Weights (shiftLetters)
open UnitDistance.BinaryTower.Slope.Coordinates
open UnitDistance.BinaryTower.Slope.Hasse (stretch positive jet_eq)
open PowerSeries Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

variable {R : Type*} [Ring R] {x : ℕ → R} {A : Cut} {L N : ℕ}

theorem shifted_anchors (h : Anchors A x L) (j : ℕ) :
    Anchors A (shiftLetters x j) L := by
  have he (i : ℕ) : shiftLetters (shiftLetters x j) i = shiftLetters x (i+j) := by
    funext n
    simp only [shiftLetters, Nat.add_assoc]
  constructor
  · intro i
    rw [he]
    exact h.fourth _
  · intro i
    rw [he]
    exact h.sparse _

def width (A : Cut) (L a : ℕ) := (A.a*a + slack A (L+2) L L) / A.b

theorem width_le {a b : ℕ} (hb : b ∈ range (width A L a + 1)) :
    A.b*b ≤ A.a*a + slack A (L+2) L L := by
  rw [mul_comm, ← Nat.le_div_iff_mul_le A.den]
  exact Nat.le_of_lt_succ (mem_range.mp hb)

variable (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    (e : PowerSeries k →+* K) (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (hX : e X ∈ (⊥ : IntermediateField F K))

def jet (A : Cut) (L j : ℕ) (f : R →+ k) : PowerSeries (field F e x N) :=
  PowerSeries.mk fun a => ∑ b ∈ range (width A L a + 1),
    param F e x N hX ^ b * readAt F e hN hx j (left f (value (series (shiftLetters x j)) a b))

variable [CharP R 2] {W : ℕ → AddSubgroup R} {F}

theorem jet_map (g : Weights W x) (hn : W (L+1) = ⊥) (h : Anchors A x L)
    (j : ℕ) (f : R →+ k) :
    PowerSeries.map (field F e x N).val.toRingHom (jet F e hN hx hX A L j f) =
      PowerSeries.map e (stretch (1+X) (scalar (shiftLetters x j) f)) := by
  have hb (a b : ℕ) (ht : width A L a < b) : value (series (shiftLetters x j)) a b = 0 := by
    apply (shifted_anchors h j).pole_bound (g.shifted j) hn
    rw [mul_comm A.b]
    exact (Nat.div_lt_iff_lt_mul A.den).mp ht
  ext a
  rw [coeff_map, jet, coeff_mk, coeff_map, positive, jet_eq _ _ a _ (hb a), map_sum, map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul, map_pow, map_mul, map_pow]
  rfl

end
end UnitDistance.Ihara.High
