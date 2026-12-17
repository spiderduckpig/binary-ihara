module

public import Ihara.SquareZero
public import Ihara.Extensions
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# The translation module inside a quartic constant extension

Over the field of order q⁴, q = 2^d, consider the elements fixed by the
q² power map. The difference of q-Frobenius and identity acts on this
space by d Jordan blocks of size two. For the dimension estimates it
suffices to bound the roots of X^q - X and use the square-zero operator
for q²-Frobenius on the whole field.
-/

namespace Ihara.Binary
open Module Polynomial
noncomputable section
set_option autoImplicit false

variable (d : ℕ) (N : Type) [Field N] [CharP N 2]

def delta : N →+ N :=
  (iterateFrobenius N 2 d).toAddMonoidHom - AddMonoidHom.id N

theorem delta_apply (x : N) : delta d N x = x^(2^d) - x := rfl

theorem delta_twice (x : N) :
    delta d N (delta d N x) = delta (d*2) N x := by
  let f := iterateFrobenius N 2 d
  change f (f x - x) - (f x - x) = x ^ (2 ^ (d*2)) - x
  have he : f (f x) = x ^ (2 ^ (d*2)) := by
    rw [pow_mul, sq,pow_mul]
    rfl
  rw [map_sub,he]
  simp only [CharTwo.sub_eq_add]
  rw [add_assoc,CharTwo.add_cancel_left]

def translations : AddSubgroup N := (delta (d*2) N).ker

theorem translations_iff (x : N) :
    x ∈ translations d N ↔ x^((2^d)^2) = x := by
  change delta (d*2) N x = 0 ↔ _
  rw [delta_apply,sub_eq_zero,pow_mul]

def frob : translations d N →+ translations d N where
  toFun x := ⟨x.val^(2^d),by
    apply (translations_iff d N _).mpr
    rw [← pow_mul,mul_comm, pow_mul, (translations_iff d N _).mp x.property]⟩
  map_zero' := Subtype.ext (map_zero (iterateFrobenius N 2 d))
  map_add' x y := Subtype.ext (map_add (iterateFrobenius N 2 d) x.val y.val)

theorem frob_apply (x : translations d N) : (frob d N x).val = x.val^(2^d) := rfl

theorem frob_twice (x : translations d N) : frob d N (frob d N x) = x := by
  apply Subtype.ext
  rw [frob_apply,frob_apply,← pow_mul,← sq]
  exact (translations_iff _ _ _).mp x.property

variable [Finite N]

omit [CharP N 2] [Finite N] in
theorem fixed_dimension (hd : 0 < d) (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (j : V → N) (hj : Function.Injective j) (hf : ∀ v, (j v)^(2^d) = j v) :
    finrank (ZMod 2) V ≤ d := by
  classical
  let _ := Fintype.ofFinite V
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  have hv : Fintype.card V = 2 ^ finrank (ZMod 2) V := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
  rw [← hv]
  by_contra! h
  have hq : 1 < 2 ^ d := Nat.one_lt_pow hd.ne' (by decide)
  apply FiniteField.X_pow_card_sub_X_ne_zero N hq
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hj
  · intro i
    rw [eval_sub,eval_pow,eval_X,hf,sub_self]
  · rw [FiniteField.X_pow_card_sub_X_natDegree_eq N hq]
    exact h

abbrev Pair (d : ℕ) := Vec (ZMod 2) d × Vec (ZMod 2) d

theorem identify (hd : 0 < d) (hN : Nat.card N = (2^d)^4) :
    ∃ e : translations d N ≃+ Pair d, ∀ x,
      e (frob d N x) = ((e x).1,(e x).2 + (e x).1) := by
  let _ := ZMod.algebra N 2
  let _ := Fintype.ofFinite N
  have hcard : Fintype.card N = (2^d)^4 := Nat.card_eq_fintype_card.symm.trans hN
  have hdim : finrank (ZMod 2) N = d*4 := by
    apply Nat.pow_right_injective (by decide : 1 < 2)
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,← pow_mul] at hcard
    exact hcard
  let T := (delta (d*2) N).toZModLinearMap 2
  have hT (x : N) : T (T x) = 0 := by
    change delta (d*2) N (delta (d*2) N x) = 0
    rw [delta_twice,delta_apply,show d*2*2 = d*4 by omega,pow_mul,← hcard,
      FiniteField.pow_card,sub_self]
  letI : Module (ZMod 2) (translations d N) :=
    inferInstanceAs (Module (ZMod 2) T.ker)
  have hU : 2*d ≤ finrank (ZMod 2) (translations d N) := by
    change 2*d ≤ finrank (ZMod 2) T.ker
    have h := square_zero_lower T hT
    omega
  let t := (frob d N - AddMonoidHom.id _).toZModLinearMap 2
  have ht (x : translations d N) : t (t x) = 0 := by
    apply Subtype.ext
    change delta d N (delta d N x.val) = 0
    rw [delta_twice]
    exact x.property
  have hk : finrank (ZMod 2) t.ker ≤ d := by
    apply fixed_dimension d N hd _ (fun x : t.ker => x.val.val)
      (Subtype.val_injective.comp Subtype.val_injective)
    intro v
    exact sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp v.property))
  obtain ⟨e,he⟩ := square_zero_coordinates t ht hU hk
  refine ⟨e.toAddEquiv,fun x => ?_⟩
  have h : x + t x = frob d N x := by
    change x + (frob d N x - x) = _
    rw [add_comm,sub_add_cancel]
  have h' := he x
  rw [h] at h'
  exact h'

end
end Ihara.Binary
