module

public import UnitDistance.Ihara.FiberData
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Algebra.CharP.Reduced

@[expose] public section

/-!
# Rational and higher-degree fibers over an algebraically closed residue field

The parameter below each degree-eight place has degree two over the prime
field. For the degree-ten places it has degree five. Both choices of the
intermediate quadratic root are retained above the quintic.
-/
namespace UnitDistance.Ihara.Seed
open Code
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {K : Type} [Field K] [CharP K 2]

theorem eval_monomial (t : K) (n : ℕ) : eval t (2^n) = t^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',eval_even,ih,pow_succ']

theorem eval283 (t : K) :
    eval t 283 = t^8+t^4+t^3+t+1 := by
  have he : 283 = ((2:ℕ)^8 ^^^ 2^4 ^^^ 2^3 ^^^ 2 ^^^ 1) := by decide +kernel
  rw [he,eval_add,eval_add,eval_add,eval_add,eval_monomial,eval_monomial,eval_monomial,
    eval2,eval_one]

theorem eval1033 (t : K) : eval t 1033 = t^10+t^3+1 := by
  have he : 1033 = ((2:ℕ)^10 ^^^ 2^3 ^^^ 1) := by decide +kernel
  rw [he,eval_add,eval_add,eval_monomial,eval_monomial,eval_one]

theorem exists283 [IsAlgClosed K] : ∃ t : K, eval t 283 = 0 := by
  let X := (Polynomial.X : Polynomial K)
  let p := X^8+X^4+X^3+X+1
  have hd : p.natDegree = 8 := by
    unfold p X
    compute_degree!
  have hp : p.degree ≠ 0 := by
    intro h
    have : p.natDegree = 0 := by simp [Polynomial.natDegree,h]
    omega
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p hp
  refine ⟨t,?_⟩
  rw [eval283]
  simpa [Polynomial.IsRoot,p,X] using ht

theorem exists1033 [IsAlgClosed K] : ∃ t : K, eval t 1033 = 0 := by
  let X := (Polynomial.X : Polynomial K)
  let p := X^10+X^3+1
  have hd : p.natDegree = 10 := by
    unfold p X
    compute_degree!
  have hp : p.degree ≠ 0 := by
    intro h
    have : p.natDegree = 0 := by simp [Polynomial.natDegree,h]
    omega
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p hp
  refine ⟨t,?_⟩
  rw [eval1033]
  simpa [Polynomial.IsRoot,p,X] using ht

def second (x : K) := x^2+x+1
def fifth (x : K) := x^5+x^2+1

theorem second_at {t : K} (ht : eval t 283 = 0) : second (eval t 188) = 0 := by
  have hc : (carry 188 188 ^^^ 188 ^^^ 1) = carry 283 67 := by decide +kernel
  have h := congrArg (eval t) hc
  rw [eval_add,eval_add,eval_carry,eval_one,eval_carry,ht,zero_mul] at h
  rw [second,pow_two]
  exact h

theorem fifth_at {t : K} (ht : eval t 1033 = 0) : fifth (eval t 314) = 0 := by
  have hc : (carry (carry (carry 314 314) (carry 314 314)) 314 ^^^ carry 314 314 ^^^ 1)
      = carry 1033 1309357709 := by decide +kernel
  have h := congrArg (eval t) hc
  simp only [eval_add,eval_carry,eval_one,ht,zero_mul] at h
  unfold fifth
  linear_combination h

namespace Row

theorem fr_add (a : Row K) (i j : ℕ) : a.fr (i+j) = (a.fr i).fr j := by
  simp [fr,pow_add,pow_mul]

theorem fr_injective (i : ℕ) : Function.Injective (fun a : Row K => a.fr i) := by
  have h : Function.Injective (iterateFrobenius K 2 i) := (iterateFrobenius K 2 i).injective
  intro a b hab
  exact Row.ext (h (congrArg Row.x hab)) (h (congrArg Row.w hab))
    (h (congrArg Row.ze hab)) (h (congrArg Row.z0 hab))
    (h (congrArg Row.z1 hab)) (h (congrArg Row.z2 hab))

/-- Raising all six coordinates to a Frobenius power preserves the equations. -/
theorem fr_valid {a : Row K} (h : a.Valid) (n : ℕ) : (a.fr n).Valid := by
  let f := iterateFrobenius K 2 n
  have hD : D (f a.x) = f (D a.x) := by simp [D]
  have hB : B (f a.x) = f (B a.x) := by simp [B]
  have ha {z u : K} (hz : AS a.x z u) : AS (f a.x) (f z) (f u) := by
    unfold AS at *
    rw [hD,hB]
    simpa only [map_mul,map_pow,map_add] using congrArg f hz
  change D (f a.x) ≠ 0 ∧ (f a.w)^2 = D (f a.x) * B (f a.x) + D (f a.x) * f a.w ∧
    AS (f a.x) (f a.ze) (B (f a.x) + f a.w) ∧ AS (f a.x) (f a.z0) 1 ∧
    AS (f a.x) (f a.z1) (f a.x) ∧ AS (f a.x) (f a.z2) ((f a.x)^2)
  refine ⟨?_,?_,?_,?_,ha h.2.2.2.2.1,?_⟩
  · rw [hD]
    exact fun he => h.1 (f.injective (he.trans (map_zero f).symm))
  · rw [hD,hB]
    simpa only [map_mul,map_pow,map_add] using congrArg f h.2.1
  · rw [hB,← map_add]
    exact ha h.2.2.1
  · simpa only [map_one] using ha h.2.2.2.1
  · simpa only [map_pow] using ha h.2.2.2.2.2

end Row

namespace Fiber
variable {I : Type} {rows : I → Row K} {d : ℕ}

def geometric (rows : I → Row K) (d : ℕ) (i : I × Fin d) : Row K :=
  (rows i.1).fr i.2.val

theorem same_of_le (h : Fiber rows d) {i j : I} {m n : Fin d} (hmn : m.val ≤ n.val)
    (he : (rows i).fr m.val = (rows j).fr n.val) : (i,m) = (j,n) := by
  have hsub : (rows j).fr (n.val - m.val) = rows i := by
    apply Row.fr_injective m.val
    change ((rows j).fr _).fr _ = (rows i).fr _
    rw [← Row.fr_add,Nat.sub_add_cancel hmn,he]
  obtain ⟨hzero,hij⟩ := h.separate j i _ (by omega) hsub
  exact Prod.ext hij.symm (Fin.ext (show m.val = n.val by omega))

theorem geometric_injective (h : Fiber rows d) :
    Function.Injective (geometric rows d) := by
  rintro ⟨i,m⟩ ⟨j,n⟩ he
  rcases le_total m.val n.val with hmn | hnm
  · exact h.same_of_le hmn he
  · exact (h.same_of_le hnm he.symm).symm

theorem geometric_valid (h : Fiber rows d) (i : I × Fin d) : (geometric rows d i).Valid :=
  Row.fr_valid (h.valid _) _

end Fiber

theorem residue_eight [IsAlgClosed K] :
    ∃ r : Unit × Three → Row K, Fiber r 8 ∧ ∀ i, second (r i).x = 0 := by
  obtain ⟨t,h⟩ := exists283 (K:=K)
  exact ⟨_,Certificate.fiber8 h,fun _ => second_at h⟩

theorem residue_ten [IsAlgClosed K] :
    ∃ r : Bool × Three → Row K, Fiber r 10 ∧ ∀ i, fifth (r i).x = 0 := by
  obtain ⟨t,h⟩ := exists1033 (K:=K)
  exact ⟨_,Certificate.fiber10 h,fun _ => fifth_at h⟩

end
end UnitDistance.Ihara.Seed
