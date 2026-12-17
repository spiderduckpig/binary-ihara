module

public import UnitDistance.Ihara.AllFibers
public import UnitDistance.Ihara.ChartValues
public import Mathlib.RingTheory.Valuation.IsTrivialOn

@[expose] public section

/-!
# The rational line supporting the prescribed fibers

The auxiliary coordinate is t = x + Q(x)⁻². Its formal derivative is
one in characteristic two, and its pole support is the five finite
primes below together with infinity. Multiplicities on this auxiliary
line have no effect on the principal-parts space.
-/
namespace UnitDistance.Ihara.Line
open Seed Polynomial Curve
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

inductive Prime
| zero
| one
| two
| three
| five
deriving DecidableEq

instance : Fintype Prime :=
  ⟨{.zero,.one,.two,.three,.five},fun i => by cases i <;> simp⟩

def poly : Prime → k[X]
  | .zero => Residue.linear false
  | .one => Residue.linear true
  | .two => Residue.quadratic
  | .three => cubic
  | .five => Residue.quintic

def deg : Prime → ℕ
  | .zero | .one => 1
  | .two => 2
  | .three => 3
  | .five => 5

theorem degree (i : Prime) : (poly i).natDegree = deg i := by
  cases i <;> simp [poly,deg,Residue.linear_degree,Residue.quadratic_degree,cubic_degree,
    Residue.quintic_degree]

theorem monic (i : Prime) : (poly i).Monic := by
  cases i
  · exact (Residue.split false).monic
  · exact (Residue.split true).monic
  · exact Residue.quadratic_monic
  · rw [poly,cubic,add_assoc]
    apply monic_X_pow_add
    exact (degree_add_le _ _).trans_lt (by norm_num)
  · exact Residue.quintic_monic

theorem irreducible (i : Prime) : Irreducible (poly i) := by
  cases i
  · exact (Residue.split false).irreducible
  · exact (Residue.split true).irreducible
  · exact Residue.irreducibles.1
  · exact cubic_irreducible
  · exact Residue.irreducibles.2

theorem poly_inj : Function.Injective poly := by
  intro i j h
  have he := congrArg natDegree h
  rw [degree,degree] at he
  have hh := congrArg (aeval (0:k)) h
  cases i <;> cases j <;> first | rfl | contradiction | solve | simp [deg] at he | simp [poly,Residue.linear,digit] at hh

theorem coprime {i j : Prime} (h : i ≠ j) : IsCoprime (poly i) (poly j) := by
  rcases (irreducible i).isCoprime_or_dvd (poly j) with hc|hd
  · exact hc
  exact (h (poly_inj (eq_of_monic_of_associated (monic i) (monic j)
    (((irreducible i).prime.dvd_prime_iff_associated (irreducible j).prime).mp hd)))).elim

def Q : k[X] := ∏ i, poly i

theorem Q_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (irreducible i).ne_zero

theorem divides (i : Prime) : poly i ∣ Q := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

variable {K Γ : Type} [Field K] [Algebra k K] [LinearOrderedCommGroupWithZero Γ]

def coord (x : K) : K := x + (aeval x Q)⁻¹ ^ 2

theorem map_coord {L : Type} [Field L] [Algebra k L] (f : K →ₐ[k] L) (x : K) :
    f (coord x) = coord (f x) := by
  rw [coord,coord,map_add,map_pow,map_inv₀,aeval_algHom_apply]

theorem nonzero {x : K} (h : Transcendental k x) {p : k[X]} (hp : p ≠ 0) :
    aeval x p ≠ 0 :=
  fun he => hp (transcendental_iff_injective.mp h (he.trans (map_zero _).symm))

variable {ν : Valuation K Γ} {x : K}

theorem high_aeval (h : 1 < ν x) {p : k[X]} (hp : p ≠ 0) :
    ν (aeval x p) = ν x ^ p.natDegree := by
  letI : ν.IsTrivialOn k := ⟨by
    intro a ha
    have he : ∀ z : k, z = 0 ∨ z = 1 := by decide +kernel
    rw [(he a).resolve_left ha,map_one,map_one]⟩
  exact valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _ h hp

theorem infinity (h : 1 < ν x) : ν (coord x) = ν x := by
  apply ν.map_add_eq_of_lt_left
  rw [map_pow,map_inv₀,high_aeval h Q_ne]
  exact (pow_le_one₀ zero_le (inv_le_one_of_one_le₀ (one_le_pow₀ h.le))).trans_lt h

theorem finite_bound (h : ν (coord x) ≤ 1) : ν x ≤ 1 := by
  by_contra! hx
  exact hx.not_ge ((infinity hx) ▸ h)

theorem inverse_bound (h : ν (coord x) ≤ 1) : ν (aeval x Q)⁻¹ ≤ 1 := by
  have hs := ν.map_sub_le h (finite_bound h)
  rw [coord,add_sub_cancel_left,map_pow] at hs
  by_contra! he
  exact hs.not_gt (one_lt_pow₀ he (by decide))

theorem at_prime (h : Transcendental k x) (hx : ν x ≤ 1) (i : Prime)
    (hp : ν (aeval x (poly i)) < 1) : 1 < ν (coord x) := by
  obtain ⟨p,hp'⟩ := divides i
  have hq : ν (aeval x Q) < 1 := by
    rw [hp',map_mul,map_mul]
    exact (mul_le_of_le_one_right zero_le (aeval_bound hx _)).trans_lt hp
  exact lt_of_not_ge fun hn => (inverse_bound hn).not_gt
    (by rw [map_inv₀]; exact (one_lt_inv₀ (ν.pos_iff.mpr (nonzero h Q_ne))).mpr hq)

theorem local_inverse (h : Transcendental k x) (ht : ν (coord x) ≤ 1) (i : Prime) :
    ν (aeval x (poly i))⁻¹ ≤ 1 := by
  rw [map_inv₀]
  exact inv_le_one_of_one_le₀ (le_of_not_gt fun hp =>
    ht.not_gt (at_prime h (finite_bound ht) i hp))

end
end UnitDistance.Ihara.Line
