module

public import UnitDistance.BinaryTower.FieldTranslations
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

/-! Moore spanning over an arbitrary overfield. A nonzero linear form
would give a polynomial with more distinct roots than its degree. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates.Moore
open Polynomial Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable {B M : Type*} [Field B] [Field M] {N : ℕ}

def vector (N : ℕ) (x : M) : Fin N → M := fun i => x^(2^i.val)

def poly (f : (Fin N → M) →ₗ[M] M) : M[X] :=
  ∑ j : Fin N, C (f (Pi.single j 1)) * X^(2^j.val)

theorem expand (f : (Fin N → M) →ₗ[M] M) (v : Fin N → M) :
    f v = ∑ j : Fin N, f (Pi.single j 1) * v j := by
  have he : ∑ j : Fin N, v j • (Pi.single j 1 : Fin N → M) = v := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · simp
  conv => lhs; rw [← he,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem evaluate (f : (Fin N → M) →ₗ[M] M) (x : M) :
    (poly f).eval x = f (vector N x) := by
  rw [expand f,poly,eval_finsetSum]
  simp only [eval_mul,eval_C,eval_pow,eval_X,vector]

theorem nonzero {f : (Fin N → M) →ₗ[M] M} (hf : f ≠ 0) : poly f ≠ 0 := by
  intro hz
  have he (j : Fin N) : f (Pi.single j 1) = 0 := by
    have hc := congrArg (fun p : M[X] => p.coeff (2^j.val)) hz
    dsimp only [poly] at hc
    rw [finsetSum_coeff,Finset.sum_eq_single j,coeff_C_mul,coeff_X_pow_self,mul_one,
      coeff_zero] at hc
    · exact hc
    · intro i _ hi
      have hn : (2:ℕ)^j.val ≠ 2^i.val := by
        intro h; exact hi (Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) h.symm))
      rw [coeff_C_mul,coeff_X_pow,ite_eq_right hn,mul_zero]
    · simp
  apply hf
  apply LinearMap.ext
  intro v
  rw [expand f]
  simp [he]

theorem span_full [Fintype B] (i : B →+* M) (hB : Fintype.card B = 2^N) :
    Submodule.span M (Set.range (fun b => vector N (i b))) = ⊤ := by
  by_contra h
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  have hu : (poly f).natDegree ≤ 2^N - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    apply natDegree_mul_le.trans
    rw [natDegree_C,natDegree_X_pow,zero_add]
    have he := Nat.pow_lt_pow_right (by decide : 1 < 2) j.isLt
    omega
  have hl : (univ.image i).card ≤ (poly f).natDegree := by
    apply card_le_degree_of_subset_roots
    intro z hz
    obtain ⟨b,_,rfl⟩ := mem_image.mp (Finset.mem_val.mp hz)
    rw [mem_roots (nonzero hf),IsRoot,evaluate]
    exact hk (Submodule.subset_span ⟨b,rfl⟩)
  rw [card_image_of_injective _ i.injective,card_univ,hB] at hl
  have : 0 < 2^N := by positivity
  omega

end
end UnitDistance.BinaryTower.Slope.Coordinates.Moore
