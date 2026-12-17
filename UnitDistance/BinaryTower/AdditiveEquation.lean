module

public import UnitDistance.BinaryTower.Coordinates
public import Mathlib.FieldTheory.SeparableClosure

@[expose] public section

/-! A separable right hand side of the additive periodic equation
implies separability of its solution. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [CharP F 2]

theorem additive_separable {N : ℕ} (hN : 0 < N) {y : K}
    (h : y-y^(2^N) ∈ separableClosure F K) : y ∈ separableClosure F K := by
  let E := separableClosure F K
  let a : E := ⟨y-y^(2^N),h⟩
  let p : Polynomial E := X-X^(2^N)-C a
  have ha : algebraMap E K a = y-y^(2^N) := rfl
  have hp : p.Separable := by
    have h2 : (2 : E) = 0 := by
      simpa only [map_ofNat,map_zero] using congrArg (algebraMap F E) (CharTwo.two_eq_zero (R:=F))
    have hz : (↑(2^N : ℕ) : E) = 0 := by
      rw [Nat.cast_pow,Nat.cast_ofNat,h2,zero_pow hN.ne']
    unfold p
    rw [separable_def,derivative_sub,derivative_sub,derivative_X,
      derivative_X_pow,derivative_C,hz,map_zero,zero_mul,sub_zero,sub_zero]
    exact isCoprime_one_right
  have he : aeval y p = 0 := by simp [p,ha]
  apply mem_separableClosure_iff.mpr
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable F
    (show IsSeparable E y from hp.of_dvd (minpoly.dvd E y he))

variable [CharP K 2]

theorem telescope (E : IntermediateField F K) (a : ℕ → K)
    (h : ∀ i, a i - a (i+1)^2 ∈ E) (n : ℕ) :
    a 0 - a n^(2^n) ∈ E := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := pow_mem (h n) (2^n : ℕ)
    have ee : (a n - a (n+1)^2)^(2^n) = (a n)^(2^n) - (a (n+1)^2)^(2^n) :=
      sub_pow_char_pow (x:=a n) (y:=a (n+1)^2) (p:=2) (n:=n)
    rw [ee,← pow_mul,← pow_succ'] at he
    simpa only [sub_add_sub_cancel] using E.add_mem ih he

end
end UnitDistance.BinaryTower.Slope.Coordinates
