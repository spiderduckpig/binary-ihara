module

public import UnitDistance.Ihara.SeriesPlace

@[expose] public section

/-!
# Reduction of Laurent series

We keep integrality and the residue in the same predicate. In particular
a zero residue is equivalent to divisibility by any element having value
equal to the value of the parameter.
-/
namespace UnitDistance.Ihara.Series
open PowerSeries LaurentSeries WithZero
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {K : Type} [Field K]

def Red (x : K⸨X⸩) (a : K) : Prop := ∃ z : K⟦X⟧, inc K z = x ∧ constantCoeff z = a

namespace Red
variable {x y p : K⸨X⸩} {a b : K}

theorem zero : Red (0 : K⸨X⸩) 0 := ⟨0,map_zero _,map_zero _⟩

theorem one : Red (1 : K⸨X⸩) 1 := ⟨1,map_one _,map_one _⟩

theorem of_series (z : K⟦X⟧) : Red (inc K z) (constantCoeff z) := ⟨z,rfl,rfl⟩

theorem of_integral (h : val K x ≤ 1) : ∃ a, Red x a := by
  obtain ⟨f,rfl⟩ := (integral_iff x).mp h
  exact ⟨_,of_series _⟩

theorem bound (h : Red x a) : val K x ≤ 1 := by
  obtain ⟨f,rfl,_⟩ := h
  exact integral f

theorem unique (h : Red x a) (g : Red x b) : a = b := by
  obtain ⟨s,rfl,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := g
  rw [inc_inj ht]

theorem add (h : Red x a) (g : Red y b) : Red (x+y) (a+b) := by
  obtain ⟨s,rfl,rfl⟩ := h
  obtain ⟨t,rfl,rfl⟩ := g
  exact ⟨s+t,map_add _ _ _,map_add _ _ _⟩

theorem neg (h : Red x a) : Red (-x) (-a) := by
  obtain ⟨s,rfl,rfl⟩ := h
  exact ⟨-s,map_neg _ _,map_neg _ _⟩

theorem sub (h : Red x a) (g : Red y b) : Red (x-y) (a-b) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add g.neg

theorem mul (h : Red x a) (g : Red y b) : Red (x*y) (a*b) := by
  obtain ⟨s,rfl,rfl⟩ := h
  obtain ⟨t,rfl,rfl⟩ := g
  exact ⟨s*t,map_mul _ _ _,map_mul _ _ _⟩

theorem pow (h : Red x a) (n : ℕ) : Red (x^n) (a^n) := by
  obtain ⟨s,rfl,rfl⟩ := h
  exact ⟨s^n,map_pow _ _ _,map_pow _ _ _⟩

theorem unit (h : Red x a) (ha : a ≠ 0) : val K x = 1 := by
  obtain ⟨s,rfl,rfl⟩ := h
  exact value_unit (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ha))

theorem inv (h : Red x a) (ha : a ≠ 0) : Red x⁻¹ a⁻¹ := by
  obtain ⟨b,hb⟩ := of_integral (x:=x⁻¹) (by rw [map_inv₀,h.unit ha,inv_one])
  have hx : x ≠ 0 := by intro hx; simpa [hx] using h.unit ha
  have he := h.mul hb
  rw [mul_inv_cancel₀ hx] at he
  rwa [eq_inv_of_mul_eq_one_right (he.unique one)] at hb

theorem small : Red x 0 ↔ val K x < 1 := by
  constructor
  · rintro ⟨z,rfl,hz⟩
    exact (small_iff z).mpr hz
  · intro h
    obtain ⟨z,rfl⟩ := (integral_iff x).mp h.le
    exact ⟨z,rfl,(small_iff z).mp h⟩

theorem param_value : Red x 0 ↔ val K x ≤ val K (param K) := by
  constructor
  · rintro ⟨z,rfl,hz⟩
    simpa only [pow_one] using (val_le_param z 1).mpr (by rwa [pow_one,X_dvd_iff])
  · exact fun h => small.mpr (h.trans_lt (param_small K))

theorem divisible (hp : val K p = val K (param K)) : Red x 0 ↔ val K (x/p) ≤ 1 := by
  rw [param_value,map_div₀,hp,div_le_one₀ ((val K).pos_iff.mpr (param_ne K))]

theorem cancel (hp : val K p = val K (param K)) : Red (p*x) 0 ↔ val K x ≤ 1 := by
  have h : p ≠ 0 := (val K).ne_zero_iff.mp (hp.trans_ne ((val K).ne_zero_iff.mpr (param_ne K)))
  rw [divisible hp,mul_div_cancel_left₀ _ h]

theorem polynomial [Algebra (ZMod 2) K] [CharP K 2] (h : Red x a)
    (q : Polynomial (ZMod 2)) : Red (Polynomial.aeval x q) (Polynomial.aeval a q) := by
  induction q using Polynomial.induction_on with
  | C b =>
    have ht : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide +kernel
    rcases ht b with rfl|rfl
    · simpa using (zero (K:=K))
    · simpa using (one (K:=K))
  | add q r hq hr =>
    rw [map_add,map_add]
    exact hq.add hr
  | monomial n b ih =>
    rw [pow_succ,← mul_assoc,map_mul (Polynomial.aeval x),map_mul (Polynomial.aeval a),
      Polynomial.aeval_X,Polynomial.aeval_X]
    exact ih.mul h

end Red
end
end UnitDistance.Ihara.Series
