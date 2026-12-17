module

public import UnitDistance.Ihara.Six.Equations
public import UnitDistance.Ihara.Six.Simple
public import Mathlib.Tactic.ComputeDegree

@[expose] public section

/-!
# The two branches above the quintic

The simple parameter assertion follows by dividing x^(#R)+x by the
minimal polynomial. The polynomial lift of y makes one branch regular
and exhibits a translate of the other with a single simple pole.
-/
namespace UnitDistance.Ihara.Six
open Seed Series LaurentSeries Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem Point.simple (p : Point) :
    val p.R (p.value (aeval indet p.poly)) = val p.R (param p.R) := by
  refine le_antisymm ?_ ?_
  · have h := p.reduces.polynomial p.poly
    rw [p.root,aeval_algHom_apply] at h
    exact Red.param_value.mp h
  let : Fintype p.R := Fintype.ofFinite _
  have ha : p.a^(2^p.d : ℕ) = p.a := by
    rw [← p.size,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card _
  have ht : aeval p.a (X^(2^p.d : ℕ)+X : k[X]) = 0 := by
    rw [map_add,map_pow,aeval_X,ha,Code.twice]
  obtain ⟨f,hf⟩ := minpoly.dvd k p.a ht
  have he := congrArg (aeval indet) hf
  rw [map_add,map_pow,aeval_X,map_mul] at he
  rw [← p.uniform,he,map_mul,map_mul]
  apply mul_le_of_le_one_right zero_le
  rw [← aeval_algHom_apply]
  exact (p.reduces.polynomial f).bound

def denominator : k[X] := X^5+(X^3+1)

theorem eval_den {K : Type} [Field K] [Algebra k K] (a : K) :
    aeval a denominator = den a := by
  rw [denominator,map_add,map_pow,aeval_X,map_add,map_pow,aeval_X,map_one,den,add_assoc]

namespace Quintic
variable (q : Quintic)

theorem polynomial : q.p.poly = denominator := by
  have hm : denominator.Monic := by
    apply monic_X_pow_add
    compute_degree!
  have hd : denominator.natDegree = 5 := by unfold denominator; compute_degree!
  exact (eq_of_monic_of_dvd_of_natDegree_le q.p.monic hm
    (minpoly.dvd k q.p.a ((eval_den q.p.a).trans q.zero))
    (hd.trans (q.p.degree.trans q.degree).symm).le).symm

theorem uniform :
    val q.p.R (den (q.p.value indet)) = val q.p.R (param q.p.R) := by
  have h := q.p.simple
  rwa [q.polynomial,← aeval_algHom_apply,eval_den] at h

end Quintic

section Branch
variable {R : Type} [Field R] [CharP R 2] {x y : R⸨X⸩} {a : R}
  (hx : Red x a) (hz : den a = 0) (hd : val R (den x) = val R (param R))
  (hy : Red y (a^4)) (hf : y^2+y = ell x)

include hx hz hd hy hf

theorem regular_branch : val R (rhs x y) ≤ 1 := by
  have hd' : den x ≠ 0 := (val R).ne_zero_iff.mp
    (hd.trans_ne ((val R).ne_zero_iff.mpr (param_ne R)))
  have hu : Red (y+approxY x+1) 1 := by
    have h₁ : Red (approxY x) (approxY a) := (hx.pow 8).add (red_ell hx)
    have h₂ := (hy.add h₁).add Red.one
    rwa [residual _ hz,Code.twice,zero_add] at h₂
  have hu' : y+approxY x+1 ≠ 0 :=
    (val R).ne_zero_iff.mp ((hu.unit one_ne_zero).trans_ne one_ne_zero)
  rw [regular_form hd' hf hu',div_eq_mul_inv]
  exact (((hx.pow 6).add hx).add (((((hx.pow 8).add (hx.pow 4)).mul
    ((red_ell hx).pow 2))).mul (hu.inv one_ne_zero))).bound

theorem ramified_branch (hl : lin a ≠ 0) : Nonempty (Ram (rhs x (y+1)) 1) := by
  let w := lin x/den x
  have hd' : den x ≠ 0 := (val R).ne_zero_iff.mp
    (hd.trans_ne ((val R).ne_zero_iff.mpr (param_ne R)))
  have hv : val R ((rhs x y+w)*param R) = 1 := by
    rw [map_mul,← hd,← map_mul,add_mul,show w*den x = lin x from div_mul_cancel₀ _ hd']
    have hsmall : val R (rhs x y*den x) < 1 := by
      rw [map_mul,hd]
      exact (mul_le_of_le_one_left zero_le (regular_branch hx hz hd hy hf)).trans_lt (param_small R)
    rw [(val R).map_add_eq_of_lt_right, (red_lin hx).unit hl]
    rw [(red_lin hx).unit hl]
    exact hsmall
  obtain ⟨r⟩ := Ram.simple hv
  refine ⟨r.translate w ?_⟩
  rw [translate_rhs]
  unfold w
  linear_combination -Code.twice ((lin x / den x)^2)

end Branch
end
end UnitDistance.Ihara.Six
