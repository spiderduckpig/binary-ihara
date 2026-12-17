module

public import UnitDistance.Ihara.Six.Closed
public import UnitDistance.Ihara.Six.Equations

@[expose] public section

/-!
# Binary certificates for both equations

An ordinary fiber is specified by the polynomial of its base point
and two residues. All calculations here use exact polynomial identities.
-/
namespace UnitDistance.Ihara.Six.Closed
open Seed Code
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem power {R : Type} [CommRing R] (x : R) (n : ℕ) : eval x (2^n) = x^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',eval_even,ih,pow_succ']

open Polynomial in
theorem specialize {R : Type} [Field R] [Algebra k R] (x : R) (n : ℕ) :
    aeval x (Code.eval (X : k[X]) n) = Code.eval x n := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    rw [eval_bit,eval_bit,map_add,map_mul,aeval_X,ih]
    cases b <;> simp

open Polynomial in
theorem degree_bound {n d : ℕ} (hd : 0 < d) (hn : n < 2^d) :
    (Code.eval (X : k[X]) n).natDegree < d := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    by_cases h : d = 0
    · subst d
      have he : n = 0 ∨ n = 1 := by norm_num at hn; omega
      rcases he with rfl|rfl <;> simp
    cases n using Nat.bitCasesOn with
    | bit b m =>
      have hm : m < 2^d := by
        rw [pow_succ] at hn
        cases b <;> simp [Nat.bit] at hn <;> omega
      rw [eval_bit]
      apply lt_of_le_of_lt (natDegree_add_le _ _)
      rw [max_lt_iff]
      refine ⟨by cases b <;> simp,?_⟩
      apply lt_of_le_of_lt (natDegree_mul_le)
      rw [natDegree_X]
      have := ih (by omega) hm
      omega

open Polynomial in
theorem exists_point (d p l : ℕ) (qs : Steps)
    (h : 0 < d ∧ p = 2^d ^^^ l ∧ l < 2^d ∧ qs.length + 1 = d ∧ passes p 2 qs = true) :
    ∃ w : Point, w.d = d ∧ Code.eval w.a p = 0 := by
  obtain ⟨h₀,hp,hl,hn,hq⟩ := h
  let f := X^d + Code.eval (X : k[X]) l
  have hm : f.Monic := by
    apply monic_X_pow_add
    exact degree_le_natDegree.trans_lt (by exact_mod_cast degree_bound h₀ hl)
  have hd : f.natDegree = d := by
    rw [show f = X^d + Code.eval (X : k[X]) l from rfl,
      natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    rw [natDegree_X_pow]
    exact degree_bound h₀ hl
  obtain ⟨w,hw,_,ht⟩ := point (m:=p) hm hd (by
    intro R _ _ _ a
    unfold f
    rw [map_add,map_pow,aeval_X,specialize,hp,Code.eval_add,power]) qs hn hq
  exact ⟨w,hw,ht⟩

variable {K : Type} [Field K] [CharP K 2] (x : K)

theorem den_eq : eval x 41 = den x := by
  rw [show 41 = (2^5 ^^^ 2^3 ^^^ 1 : ℕ) by decide +kernel,
    eval_add,eval_add,power,power,eval_one,den]

theorem ell_eq : eval x 10 = ell x := by
  rw [show 10 = (2^3 ^^^ 2 : ℕ) by decide +kernel,eval_add,power,eval2,ell]

theorem top_eq : eval x 610 = top x := by
  rw [show 610 = (2^9 ^^^ 2^6 ^^^ 2^5 ^^^ 2 : ℕ) by decide +kernel,
    eval_add,eval_add,eval_add,power,power,power,eval2,top]

theorem slope_eq : eval x 272 = slope x := by
  rw [show 272 = (2^8 ^^^ 2^4 : ℕ) by decide +kernel,eval_add,power,power,slope]

theorem lin_eq : eval x 20 = lin x := by
  rw [show 20 = (2^4 ^^^ 2^2 : ℕ) by decide +kernel,eval_add,power,power,lin]

theorem fiber (d p l y z u q f g : ℕ) (qs : Steps)
    (h : (0 < d ∧ p = 2^d ^^^ l ∧ l < 2^d ∧ qs.length + 1 = d ∧ passes p 2 qs = true) ∧
      carry 41 u = 1 ^^^ carry p q ∧
      carry y y ^^^ y = 10 ^^^ carry p f ∧
      carry (carry z z ^^^ z) (carry 41 41) = (610 ^^^ carry 272 y) ^^^ carry p g) :
    Nonempty (Fiber d) := by
  obtain ⟨w,hw,ht⟩ := exists_point _ _ _ _ h.1
  have hu := Certificate.unit ht _ _ _ h.2.1
  have hf := Certificate.congr ht _ _ _ h.2.2.1
  have hg := Certificate.congr ht _ _ _ h.2.2.2
  rw [den_eq] at hu
  rw [eval_add,eval_carry,ell_eq,← pow_two] at hf
  rw [eval_carry,eval_add,eval_carry,eval_carry,eval_add,eval_carry,
    den_eq,top_eq,slope_eq,← pow_two,← pow_two] at hg
  exact ⟨⟨w,hw,eval w.a y,eval w.a z,hu,hf,(eq_div_iff (pow_ne_zero _ hu)).mpr hg⟩⟩

end
end UnitDistance.Ihara.Six.Closed
