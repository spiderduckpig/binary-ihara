module

public import UnitDistance.Ihara.Fiber

@[expose] public section

/-!
# Verifying finite-field computations as polynomial identities

No table of finite-field operations is trusted. Multiples of an arbitrary
annihilating polynomial can be discarded at each squaring. A witness to
nonvanishing is a polynomial inverse modulo that same polynomial.
-/
namespace UnitDistance.Ihara.Seed.Certificate
open Code
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

def b (x : ℕ) := carry x x ^^^ x
def d (x : ℕ) := carry (carry x x) x ^^^ x ^^^ 1
def start (x w : ℕ) := carry (d x) (b x ^^^ w)
def rhs (x z : ℕ) := carry (carry (carry (d x) (d x)) (d x)) (b z)

def reductions (p a : ℕ) : List ℕ → ℕ
  | [] => a
  | q :: qs => reductions p (carry a a ^^^ carry p q) qs

variable {K : Type} [Field K] [CharP K 2] {t : K} {p : ℕ}

theorem eval_b (t : K) (x : ℕ) : eval t (b x) = B (eval t x) := by
  rw [b,eval_add,eval_carry,B,pow_two]

theorem eval_d (t : K) (x : ℕ) : eval t (d x) = D (eval t x) := by
  rw [d,eval_add,eval_add,eval_carry,eval_carry,eval_one,D,pow_succ,pow_two]

theorem congr (ht : eval t p = 0) (a c q : ℕ) (h : a = c ^^^ carry p q) :
    eval t a = eval t c := by
  rw [h,eval_add,eval_carry,ht,zero_mul,add_zero]

theorem unit (ht : eval t p = 0) (a u q : ℕ) (h : carry a u = 1 ^^^ carry p q) :
    eval t a ≠ 0 := by
  have he := congr ht _ _ q h
  rw [eval_carry,eval_one] at he
  intro ha
  rw [ha,zero_mul] at he
  exact zero_ne_one he

theorem denominator (ht : eval t p = 0) (x u q : ℕ) (h : carry (d x) u = 1 ^^^ carry p q) :
    D (eval t x) ≠ 0 := by
  rw [← eval_d]
  exact unit ht _ u q h

theorem initial (ht : eval t p = 0) (x w q : ℕ)
    (h : carry w w = start x w ^^^ carry p q) :
    eval t w ^ 2 = D (eval t x) * B (eval t x) + D (eval t x) * eval t w := by
  have he := congr ht _ _ q h
  rw [start,eval_carry,eval_carry,eval_add,eval_b,eval_d,mul_add] at he
  rw [pow_two]
  exact he

theorem as_eq (ht : eval t p = 0) (x z f q : ℕ)
    (h : rhs x z = carry (b x) f ^^^ carry p q) :
    AS (eval t x) (eval t z) (eval t f) := by
  have he := congr ht _ _ q h
  simp only [rhs,eval_carry,eval_b,eval_d] at he
  unfold AS
  rw [pow_succ,pow_two]
  exact he

theorem reduced (ht : eval t p = 0) (a : ℕ) (qs : List ℕ) :
    eval t (reductions p a qs) = eval t a ^ (2^qs.length : ℕ) := by
  induction qs generalizing a with
  | nil => simp [reductions]
  | cons q qs ih =>
    rw [reductions,ih,eval_add,eval_carry,eval_carry,ht,zero_mul,add_zero,
      List.length_cons,pow_succ',← pow_two,← pow_mul]

theorem power_eq (ht : eval t p = 0) (a c : ℕ) (qs : List ℕ)
    (h : reductions p a qs = c) : eval t a ^ (2^qs.length : ℕ) = eval t c := by
  rw [← reduced ht,h]

theorem power_ne (ht : eval t p = 0) (a c : ℕ) (qs : List ℕ) (u q : ℕ)
    (h : carry (reductions p a qs ^^^ c) u = 1 ^^^ carry p q) :
    eval t a ^ (2^qs.length : ℕ) ≠ eval t c := by
  have he := unit ht _ u q h
  rw [eval_add,reduced ht] at he
  intro heq
  rw [heq,twice] at he
  exact he rfl

end
end UnitDistance.Ihara.Seed.Certificate
