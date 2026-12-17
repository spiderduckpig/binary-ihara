module

public import UnitDistance.BinaryTower.FirstPeriod
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

/-! At the simple pole put t = 1/s. The inverse of a first-coordinate
solution has an Eisenstein polynomial of degree q. This calculation
also applies after unramified extension of the constants. -/
namespace UnitDistance.BinaryTower.Slope.Pole
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R] {q : ℕ} {t : R}

def lower (q : ℕ) (t : R) := C t - C t * X^(q-1)
def equation (q : ℕ) (t : R) := X^q + lower q t

theorem lower_degree (h : 1 < q) (t : R) : (lower q t).natDegree < q := by
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  apply max_lt
  · rw [natDegree_C]; omega
  · apply lt_of_le_of_lt (natDegree_mul_le)
    rw [natDegree_C,natDegree_X_pow]; omega

theorem monic (h : 1 < q) (t : R) : (equation q t).Monic :=
  monic_X_pow_add (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (lower_degree h t)))

theorem degree_eq (h : 1 < q) (t : R) : (equation q t).natDegree = q := by
  rw [equation,natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X_pow]; exact lower_degree h t

theorem eis (h : 1 < q) {P : Ideal R} (hp : P.IsPrime) (ht : t ∈ P) (hu : t ∉ P^2) :
    (equation q t).IsEisensteinAt P := by
  apply (monic h t).isEisensteinAt_of_mem_of_notMem hp.ne_top
  · intro i hi
    rw [degree_eq h] at hi
    rw [equation,lower,coeff_add,coeff_X_pow,ite_eq_right (by omega),zero_add,
      coeff_sub,coeff_C_mul]
    apply Ideal.sub_mem
    · rw [coeff_C]; split
      · exact ht
      exact P.zero_mem
    · exact Ideal.mul_mem_right _ _ ht
  · rw [equation,lower,coeff_add,coeff_X_pow,ite_eq_right (by omega),zero_add,
      coeff_sub,coeff_C_mul,coeff_X_pow,ite_eq_right (by omega),mul_zero,sub_zero,coeff_C_zero]
    exact hu

theorem irreducible {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [IsIntegrallyClosed R] (h : 1 < q) {P : Ideal R} (hp : P.IsPrime)
    (ht : t ∈ P) (hu : t ∉ P^2) :
    Irreducible ((equation q t).map (algebraMap R K)) := by
  apply (monic h t).irreducible_iff_irreducible_map_fraction_map.mp
  exact (eis h hp ht hu).irreducible hp (monic h t).isPrimitive
    (by rw [degree_eq h]; omega)

variable {K M : Type*} [Field K] [Field M] [Algebra R K] [Algebra K M]

theorem at_inverse (hq : 1 < q) {y : M} (hy : algebraMap K M (algebraMap R K t)*(y-y^q)=1) :
    aeval y⁻¹ ((equation q t).map (algebraMap R K)) = 0 := by
  have hz : y ≠ 0 := by
    intro he
    rw [he,zero_pow (by omega : q ≠ 0),sub_zero,mul_zero] at hy
    exact zero_ne_one hy
  simp only [equation,lower,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_C,Polynomial.map_X,Polynomial.map_mul,map_add,map_sub,map_pow,map_mul,
    aeval_X,aeval_C]
  have he : (y⁻¹)^(q-1) = y*(y⁻¹)^q := by
    conv => rhs; arg 2; rw [← Nat.sub_add_cancel (by omega : 1 ≤ q),pow_succ']
    rw [← mul_assoc,mul_inv_cancel₀ hz,one_mul]
  rw [he]
  have hh : y^q*(y⁻¹)^q = 1 := by rw [← mul_pow,mul_inv_cancel₀ hz,one_pow]
  linear_combination -(y⁻¹)^q * hy -
    algebraMap K M (algebraMap R K t) * hh

theorem translations [IsIntegrallyClosed R] [IsFractionRing R K] [Normal K M]
    [CharP M 2] {P : Ideal R} (hp : P.IsPrime) (ht : t ∈ P) (hu : t ∉ P^2)
    {N : ℕ} (hn : 0 < N) {y : M}
    (hy : algebraMap K M (algebraMap R K t)*(y-y^(2^N))=1)
    {z : M} (hz : z^(2^N) = z) : ∃ σ : Gal(M/K), σ y = y+z := by
  have hq : 1 < 2^N := Nat.one_lt_pow hn.ne' (by decide)
  have hm := (monic hq t).map (algebraMap R K)
  have hf := minpoly.eq_of_irreducible_of_monic (irreducible (K:=K) hq hp ht hu)
    (at_inverse hq hy) hm
  have he : aeval (y+z)⁻¹ (minpoly K y⁻¹) = 0 := by
    rw [← hf]
    apply at_inverse hq
    rw [add_pow_char_pow (p:=2) (n:=N),hz,add_sub_add_right_eq_sub,hy]
  obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _) he
  rw [map_inv₀,inv_inj] at hσ
  exact ⟨σ,hσ⟩

end
end UnitDistance.BinaryTower.Slope.Pole
