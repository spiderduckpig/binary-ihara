module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

@[expose] public section

/-!
# Interpolation on a translate of the prime field

For points a_i with a_i - a_j = i - j the cardinal polynomials
1 - (X - a_i)^(p - 1) avoid every denominator. The integral result
works uniformly, including at primes dividing the extension degree.
-/

namespace Ihara.Interpolate

open Polynomial Finset
noncomputable section
set_option autoImplicit false

variable {p : ℕ} [hp : Fact p.Prime] {R S Ω : Type} [CommRing R] [CommRing S] [Field Ω]

def formula (a b : ZMod p → R) : R[X] :=
  ∑ i, C (b i) * (1 - (X - C (a i)) ^ (p-1))

theorem natural (a b : ZMod p → R) (f : R →+* S) :
    (formula a b).map f = formula (fun i => f (a i)) (fun i => f (b i)) := by
  simp only [formula,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_pow,map_X,map_C]

theorem invariant (a b : ZMod p → R) (f : R →+* R) (t : ZMod p)
    (ha : ∀ i, f (a i) = a (t+i)) (hb : ∀ i, f (b i) = b (t+i)) :
    (formula a b).map f = formula a b := by
  rw [natural]
  exact Fintype.sum_equiv (Equiv.addLeft t) _ _ (by intro i; simp only [ha,hb]; rfl)

theorem integral (O : Type) [CommRing O] [Algebra O Ω] (a b : ZMod p → Ω)
    (ha : ∀ i, IsIntegral O (a i)) (hb : ∀ i, IsIntegral O (b i)) (n : ℕ) :
    IsIntegral O ((formula a b).coeff n) := by
  let u : ZMod p → integralClosure O Ω := fun i => ⟨a i,ha i⟩
  let v : ZMod p → integralClosure O Ω := fun i => ⟨b i,hb i⟩
  let j := (integralClosure O Ω).val.toRingHom
  have h : (formula u v).map j = formula a b := natural u v j
  rw [← h,coeff_map]
  exact ((formula u v).coeff n).property

theorem degree_lt (a b : ZMod p → Ω) : (formula a b).natDegree < p := by
  apply lt_of_le_of_lt _ (Nat.sub_lt hp.out.pos Nat.one_pos)
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_sub_le _ _).trans
  refine max_le (by simp) (natDegree_pow_le.trans ?_)
  rw [natDegree_X_sub_C,mul_one]

variable [CharP Ω p]

theorem evaluate (a b : ZMod p → Ω) (z : Ω)
    (ha : ∀ i, a i = z + ZMod.castHom (m := p) dvd_rfl Ω i) (j : ZMod p) :
    (formula a b).eval (a j) = b j := by
  rw [formula,eval_finsetSum,sum_eq_single_of_mem j (mem_univ j)]
  · simp [zero_pow (show p - 1 ≠ 0 from Nat.sub_ne_zero_of_lt hp.out.one_lt)]
  · intro i _ hi
    have he : (a j - a i)^(p-1) = 1 := by
      rw [ha,ha,add_sub_add_left_eq_sub,← map_sub,← map_pow,
        ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hi.symm),map_one]
    rw [eval_mul,eval_sub,eval_one,eval_pow,eval_sub,eval_X,eval_C,eval_C,he,sub_self,mul_zero]

end
end Ihara.Interpolate
