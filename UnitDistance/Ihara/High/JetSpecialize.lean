module

public import UnitDistance.Ihara.High.JetRecurrence
public import UnitDistance.BinaryTower.Specialize

@[expose] public section

/-! In characteristic two each positive coefficient of a squared
series is determined by lower coefficients. This gives agreement
between the finite jets and the expansion at every conjugate. -/
namespace UnitDistance.Ihara.High
open UnitDistance.BinaryTower.Slope (Weights value series)
open UnitDistance.BinaryTower.Slope.Weights (shiftLetters)
open UnitDistance.BinaryTower.Slope.Coordinates
open UnitDistance.BinaryTower.Slope.Hasse (Expansion initial product_square embedSeries)
open PowerSeries Finset
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

variable {B E : Type} [Field B] [Field E] [CharP E 2]
variable {R : Type} [Ring R] [CharP R 2] {x : ℕ → R} {W : ℕ → AddSubgroup R}
    {A : Cut} {L N : ℕ} {F K : Type} [Field F] [Field K] [Algebra F K]
    (e : PowerSeries k →+* K) (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (hX : e X ∈ (⊥ : IntermediateField F K)) (w : field F e x N →+* E)
    [Algebra (Laurent B) E] (T : Expansion B E)

theorem specialize (h₀ : W 0 = ⊤) (hn : W (L+1) = ⊥) (g : Weights W x) (h : Anchors A x L)
    (ht : embedSeries B E X * w (param F e x N hX) = 1) (j : ℕ) (f : R →+ k) :
    T.op (point e hN hx w j f) = PowerSeries.map w (jet F e hN hx hX A L j f) := by
  ext a
  induction a using Nat.strong_induction_on generalizing j f with
  | h a ih =>
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,T.start,
        initial,jet_start e hN hx hX g hn h]; rfl
    rw [point_eq e hN hx w hX h₀ hn g,jet_rec e hN hx hX h₀ hn g h,
      map_sum,map_sum,map_sum,map_sum]
    apply sum_congr rfl
    intro i _
    simp only [map_mul,map_pow,T.inverse ht,map_C,map_add,map_one,map_X]
    exact product_square _ ha (fun b hb => ih b hb _ _)

theorem coefficient (h₀ : W 0 = ⊤) (hn : W (L+1) = ⊥) (g : Weights W x) (h : Anchors A x L)
    (ht : embedSeries B E X * w (param F e x N hX) = 1) (j : ℕ) (f : R →+ k) (a : ℕ) :
    coeff a (T.op (point e hN hx w j f)) = ∑ b ∈ range (width A L a + 1),
      w (param F e x N hX)^b *
        point e hN hx w j (left f (value (series (shiftLetters x j)) a b)) := by
  rw [specialize e hN hx hX w T h₀ hn g h ht,coeff_map,jet,coeff_mk,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,map_pow]
  rfl

end
end UnitDistance.Ihara.High
