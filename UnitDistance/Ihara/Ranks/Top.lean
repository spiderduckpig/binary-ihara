module

public import UnitDistance.BinaryTower.Anchors
public import UnitDistance.Ihara.High.Cut

@[expose] public section

/-!
# Taylor order with carries limited by the top letter

At Taylor index at most 2^j the weight of a single letter cannot exceed
2^j. Counting all the resulting copies of this highest letter gives an
additive quotient term alongside the population count of the low bits.
The Lucas substitution argument proves this directly in every filtered
algebra, before imposing any of the equations.
-/
namespace UnitDistance.Ihara.High
open UnitDistance.BinaryTower Slope Trace.Raw
open Slope.Weights (shiftLetters)
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

theorem weight_small (j m : ℕ) (h : m < 2*(2^j)) : weight j m = ones m := by
  have hp : 0 < 2^j := by positivity
  have hu : m / 2^j < 2 := (Nat.div_lt_iff_lt_mul hp).mpr h
  have hw : ones (m / 2^j) = m / 2^j := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hu) with he|he <;>
      rw [he] <;> decide +kernel
  have hh := ones_block j (m % 2^j) (m / 2^j) (Nat.mod_lt _ hp)
  rw [Nat.mod_add_div,hw] at hh
  exact (Nat.add_comm _ _).trans hh.symm

theorem weight_add (j x y : ℕ) : weight j (x+y) ≤ weight j x + weight j y := by
  have hp : 0 < 2^j := by positivity
  let r := x%2^j + y%2^j
  let q := x/2^j + y/2^j
  have hr : r < 2*(2^j) := by
    have hx := Nat.mod_lt x hp
    have hy := Nat.mod_lt y hp
    unfold r
    omega
  have hs : x+y = r + 2^j*q := by
    unfold r q
    rw [Nat.mul_add,add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]
  have he : weight j (x+y) = weight j r + q := by
    rw [hs,weight,Nat.add_mul_div_left _ _ hp,Nat.add_mul_mod_self_left,weight]
    omega
  rw [he,weight_small j r hr]
  have ht := ones_add (x%2^j) (y%2^j)
  unfold weight r q
  omega

theorem weight_scale (L j m : ℕ) : weight (L+j) (2^L*m) = weight j m := by
  rw [weight,pow_add,Nat.mul_div_mul_left _ _ (by positivity),Nat.mul_mod_mul_left,
    times_power_ones]
  rfl

theorem at_least_three {C : Cut} {L j m : ℕ} (h : label C L j m) :
    3 ≤ weight j m := by
  rcases h with ⟨rfl,rfl⟩ | ⟨_,_,h₁,_⟩
  · decide +kernel
  have hp : 0 < 2^j := by positivity
  have hl : 2*(2^j) < m := by
    apply (Nat.mul_lt_mul_left C.den).mp
    rw [← Nat.mul_assoc,Nat.mul_comm C.b 2]
    exact (Nat.mul_lt_mul_of_pos_right C.lo hp).trans h₁
  have hq : 2 ≤ m/2^j := (Nat.le_div_iff_mul_le hp).mpr hl.le
  unfold weight
  by_cases hq' : m/2^j = 2
  · have hr := Nat.mod_add_div m (2^j)
    rw [hq',Nat.mul_comm (2^j) 2] at hr
    have := ones_pos (show 0 < m%2^j by omega)
    omega
  · omega

variable {R : Type*} [Ring R] [CharP R 2] {W : ℕ → AddSubgroup R} {x : ℕ → R}

theorem weight_support (g : Weights W x) (j b : ℕ) :
    ∀ a, 0 < a → a ≤ 2^j → value (series x) a b ∈ W (weight j b) := by
  let A := 2^j
  have hA : 0 < A := by unfold A; positivity
  change ∀ a, 0 < a → a ≤ A → value (series x) a b ∈ W (weight j b)
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a ha ha'
    by_cases hb : A < b
    · have hp : 0 < b := by omega
      let T := W (weight j b)
      let f := QuotientAddGroup.mk' T
      have prod (u c : ℕ) (hu : 0 < u) (hw : u ≤ A) (hv : c ≤ A) :
          ∀ i < c, ∀ y z, y+z=b → value (series x) u y * value (series x) (c-i) z ∈ T := by
        intro i hi y z hyz
        by_cases hy : y=0
        · rw [hy,qc_value x hu,qc_zero,zero_mul]
          exact T.zero_mem
        by_cases hz : z=0
        · rw [hz,qc_value x (show 0 < c-i by omega),qc_zero,mul_zero]
          exact T.zero_mem
        exact g.anti ((congrArg (weight j) hyz.symm).le.trans (weight_add j y z)) (g.mul (ih y (by omega) _ hu hw)
          (ih z (by omega) _ (by omega) (by omega)))
      apply (QuotientAddGroup.eq_zero_iff _).mp
      refine order_support hb (fun i => f (value (series x) i b)) ?_ ?_ ?_ ha ha'
      · intro h
        rw [normalized x hp (by omega),map_zero]
      · intro i hi hn
        have hi' : 0 < 2^i := by positivity
        have h := substitute_self (series x) hi' T (prod _ _ hi' hi hi)
        rw [ite_eq_right hn,sub_zero] at h
        exact (QuotientAddGroup.eq_zero_iff _).mpr h
      · intro u c hu hc hw hv hca
        have h := (QuotientAddGroup.eq_zero_iff _).mpr
          (substitute (series x) hu T (prod _ _ hu hw hv) hca)
        change f (_ - _) = 0 at h
        rw [map_sub,sub_eq_zero] at h
        simpa only [apply_ite f,map_zero] using h
    · have hl : weight j b = ones b := weight_small j b (by change b < 2*A; omega)
      rw [hl]
      exact g.digits _ _

theorem scale_value (g : Weights W x) (L j m : ℕ) :
    value (series x) (2^(L+j)) (2^L*m) ∈ W (weight j m) := by
  have h := weight_support g (L+j) (2^L*m) _ (by positivity) le_rfl
  rw [weight_scale] at h
  exact h

theorem scale_depth (g : Weights W x) (i L j m : ℕ) :
    atScale (shiftLetters x i) L j m ∈ W (weight j m) := by
  have h := scale_value (g.shifted i) L j m
  rw [qc_value _ (by positivity)] at h
  exact h

end
end UnitDistance.Ihara.High
