module

public import UnitDistance.Ihara.Six.Point
public import UnitDistance.Ihara.FiberCode
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-!
# Certificates for the exact degree of a closed point

At each squaring we discard a multiple of the annihilating polynomial.
A Bézout witness proves the new value differs from the generator. This
excludes every smaller residue field without any choice of field model.
-/
namespace UnitDistance.Ihara.Six.Closed
open Seed Code
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

abbrev Steps := List (ℕ × ℕ × ℕ)

def passes (p a : ℕ) : Steps → Bool
  | [] => true
  | (q,u,v) :: qs =>
    let b := carry a a ^^^ carry p q
    (carry (b ^^^ 2) u == 1 ^^^ carry p v) && passes p b qs

theorem delay {K : Type} [Field K] [CharP K 2] {x : K} {p a : ℕ} {qs : Steps}
    (hx : eval x p = 0) (h : passes p a qs = true)
    (n : ℕ) (hn : 0 < n) (hm : n ≤ qs.length) : eval x a ^ (2^n : ℕ) ≠ x := by
  induction qs generalizing a n with
  | nil => simp at hm; omega
  | cons f qs ih =>
    obtain ⟨q,u,v⟩ := f
    let b := carry a a ^^^ carry p q
    change ((carry (b ^^^ 2) u == 1 ^^^ carry p v) && passes p b qs) = true at h
    rw [Bool.and_eq_true,beq_iff_eq] at h
    have hb : eval x b = eval x a ^ 2 := by
      unfold b
      rw [eval_add,eval_carry,eval_carry,hx,zero_mul,add_zero,pow_two]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ',pow_mul,← hb]
    cases m with
    | zero =>
      have hs := Certificate.unit hx (b ^^^ 2) u v h.1
      rw [eval_add,eval2] at hs
      rw [pow_zero,pow_one]
      intro he
      apply hs
      rw [he,twice]
    | succ m =>
      rw [List.length_cons] at hm
      exact ih h.2 _ (by omega) (by omega)

open Polynomial in
theorem point {p : k[X]} {d m : ℕ} (hp : p.Monic) (hd : p.natDegree = d)
    (he : ∀ {K : Type} [Field K] [CharP K 2] [Algebra k K] (a : K),
      aeval a p = Code.eval a m)
    (qs : Steps) (hn : qs.length + 1 = d) (h : passes m 2 qs = true) :
    ∃ w : Point, w.d = d ∧ w.poly = p ∧ Code.eval w.a m = 0 := by
  have h₀ : p.degree ≠ 0 := by
    rw [degree_eq_natDegree hp.ne_zero,hd]
    exact_mod_cast (show d ≠ 0 by omega)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure k) p h₀
  have hi : IsIntegral k x := ⟨p,hp,hx⟩
  let R := Seed.rational x
  let : FiniteDimensional k R := IntermediateField.adjoin.finiteDimensional hi
  let : Finite R := Module.finite_of_finite k
  let : Fintype R := Fintype.ofFinite R
  let e := (minpoly k x).natDegree
  have hcard : Nat.card R = 2 ^ e := by
    rw [Module.natCard_eq_pow_finrank (K:=k),Nat.card_zmod,IntermediateField.adjoin.finrank hi]
  have hdvd := minpoly.dvd k x hx
  have hed : e = d := by
    refine le_antisymm ((natDegree_le_of_dvd hdvd hp.ne_zero).trans hd.le) ?_
    by_contra! hl
    have hc := FiniteField.pow_card (gen x)
    rw [Nat.card_eq_fintype_card] at hcard
    rw [hcard] at hc
    have hne := delay ((he x).symm.trans hx) h e (minpoly.natDegree_pos hi) (by omega)
    rw [eval2] at hne
    apply hne
    have hf := congrArg R.val hc
    rw [map_pow] at hf
    exact hf
  have hall (z : R) : z ∈ Seed.rational (gen x) :=
    (IntermediateField.mem_adjoin_simple_iff k z).mpr (Line.gen_rep z)
  let w : Point := { R := R, a := gen x, all := hall, d := d, size := hed ▸ hcard }
  have hw : w.poly = p := by
    change minpoly k (gen x) = p
    rw [← minpoly.algHom_eq R.val R.val.injective]
    exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hp hdvd (hd.trans hed.symm).le).symm
  exact ⟨w,rfl,hw,by rw [← he,← hw]; exact w.root⟩

end
end UnitDistance.Ihara.Six.Closed
