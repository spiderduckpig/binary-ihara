module

public import UnitDistance.BinaryTower.Outside
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

/-!
# Taylor coefficients in characteristic two

Lucas's congruence cuts a binomial coefficient down to a single
containment of binary digits. Disjoint unions add without carrying.
-/
namespace UnitDistance.BinaryTower.Slope
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem digits_sum (x y : ℕ) : (x ||| y) + (x &&& y) = x + y := by
  induction x using Nat.binaryRec generalizing y with
  | zero => simp
  | bit t x ih =>
    rw [← Nat.bit_bodd_div2 y,Nat.lor_bit,Nat.land_bit]
    have hm := ih y.div2
    cases t <;> cases y.bodd <;> simp [Nat.bit] <;> omega

theorem bit_add {u v : ℕ} (h : u &&& v = 0) (b : ℕ) :
    bit (u+v) b ↔ bit u b ∧ bit v b := by
  have he := digits_sum u v
  rw [h,Nat.add_zero] at he
  rw [← he]
  unfold bit
  constructor
  · intro hn
    have hu := congrArg (fun x => x &&& u) hn
    have hv := congrArg (fun x => x &&& v) hn
    have h' := (Nat.and_comm v u).trans h
    simp only [Nat.and_assoc,Nat.and_or_distrib_right,Nat.and_self,h,h',Nat.or_zero,Nat.zero_or] at hu hv
    exact ⟨hu,hv⟩
  · rintro ⟨hu,hv⟩
    rw [Nat.and_or_distrib_left,hu,hv]

theorem trim (b : Bool) (n : ℕ) :
    Nat.bit b n % 2 = b.toNat ∧ Nat.bit b n / 2 = n := by
  cases b <;> simp [Nat.bit] <;> omega

theorem lucas (n k : ℕ) : (n.choose k)%2 = 1 ↔ bit k n := by
  induction k using Nat.binaryRec generalizing n with
  | zero => simp [bit]
  | bit t k ih =>
    rw [← Nat.bit_bodd_div2 n]
    generalize n.bodd = u
    generalize n.div2 = m
    have hl : ((Nat.bit u m).choose (Nat.bit t k))%2 =
        ((u.toNat.choose t.toNat)*(m.choose k))%2 := by
      have he := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n:=Nat.bit u m) (k:=Nat.bit t k) (p:=2)
      rw [(trim u m).1,(trim t k).1,(trim u m).2,(trim t k).2] at he
      exact he
    have hh := ih m
    rw [hl,bit,Nat.land_bit]
    unfold bit at hh
    cases u <;> cases t <;>
      norm_num [Nat.bit,Nat.choose] <;> omega

variable {R : Type*} [Ring R] [CharP R 2]

theorem choose_eq (n k : ℕ) : (n.choose k : R) = if bit k n then 1 else 0 := by
  rw [CharP.cast_eq_mod R 2 (n.choose k)]
  by_cases h : bit k n
  · rw [ite_eq_left h,(lucas n k).mpr h,Nat.cast_one]
  · have hk := mt (lucas n k).mp h
    rw [ite_eq_right h,show n.choose k % 2 = 0 by omega,Nat.cast_zero]

end UnitDistance.BinaryTower.Slope
