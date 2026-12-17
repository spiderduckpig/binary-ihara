module

public import UnitDistance.BinaryTower.JetRecurrence

@[expose] public section

/-! The Taylor expansion taken in the splitting field agrees with the
finite expressions over the original field, for every conjugate. In
characteristic two each positive coefficient on the right-hand side
of the recurrence depends only on strictly lower indices. -/
namespace UnitDistance.BinaryTower.Slope.Hasse
open PowerSeries Finset Coordinates Weights
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

variable {B E : Type} [Field B] [Field E] [CharP E 2]

theorem Expansion.constants [Algebra (Laurent B) E] (T : Expansion B E)
    {n : ℕ} (hn : 0 < n) {z : E} (hz : z^(2^n) = z) :
    T.op z = PowerSeries.C z := by
  letI : CharP (PowerSeries E) 2 := charP_of_injective_ringHom PowerSeries.C_injective 2
  let w := T.op z - PowerSeries.C z
  have hw : w^(2^n) = w := by
    unfold w
    rw [sub_pow_char_pow (p:=2),← map_pow,← map_pow,hz]
  have hp : 1 < 2^n := one_lt_pow₀ (by decide) hn.ne'
  have h₀ : constantCoeff (1 - w^(2^n-1)) = 1 := by
    rw [map_sub,map_one,map_pow,show constantCoeff w = 0 by simp [w,T.start],
      zero_pow (by omega : 2^n-1 ≠ 0),sub_zero]
  have hu : IsUnit (1 - w^(2^n-1)) := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [h₀]; exact isUnit_one)
  have he : w * (1 - w^(2^n-1)) = 0 := by
    rw [mul_sub,mul_one,← pow_succ',Nat.sub_add_cancel (by omega),hw,sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hu.ne_zero)

theorem product_square {P Q : PowerSeries E} (z : PowerSeries E) {a : ℕ}
    (ha : 0 < a) (h : ∀ b, b < a → coeff b P = coeff b Q) :
    coeff a (z*P^2) = coeff a (z*Q^2) := by
  letI : CharP (PowerSeries E) 2 := charP_of_injective_ringHom PowerSeries.C_injective 2
  rw [← sub_eq_zero,← map_sub,← mul_sub,← sub_pow_char (p:=2),pow_two,coeff_mul]
  apply sum_eq_zero
  intro i hi
  have he := mem_antidiagonal.mp hi
  rw [coeff_mul]
  suffices (∑ j ∈ antidiagonal i.2, coeff j.1 (P-Q) * coeff j.2 (P-Q)) = 0 by
    rw [this,mul_zero]
  apply sum_eq_zero
  intro j hj
  have hf := mem_antidiagonal.mp hj
  by_cases hu : j.1 < a
  · rw [map_sub,h _ hu,sub_self,zero_mul]
  · rw [map_sub,map_sub,h j.2 (by omega),sub_self,mul_zero]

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
end UnitDistance.BinaryTower.Slope.Hasse
