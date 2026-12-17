module

public import Ihara.Translation
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# The binary local group in coordinates

Write the element of order four in two bits, followed by translation
coordinates of degrees one and two. Its multiplication contributes
both a carry in the first slot and a Frobenius shear in every other slot.
-/

namespace Ihara.Binary
noncomputable section
set_option autoImplicit false

def bit (i : ZMod 4) : ZMod 2 := i.val
def carry (i : ZMod 4) : ZMod 2 := (i.val / 2 : ℕ)
def joinBits (a b : ZMod 2) : ZMod 4 := (a.val + 2*b.val : ℕ)

theorem bits_inverse : ∀ i, joinBits (bit i) (carry i) = i := by decide +kernel

theorem join_inverse : ∀ a b, bit (joinBits a b) = a ∧ carry (joinBits a b) = b := by
  decide +kernel

theorem bit_add : ∀ i j, bit (i+j) = bit i + bit j := by decide +kernel

theorem carry_add : ∀ i j, carry (i+j) = carry i + carry j + bit i * bit j := by
  decide +kernel

variable (d : ℕ)

def pack : (ZMod 4 × Pair d) ≃ Extension (factor d) where
  toFun u := ⟨Fin.cons (bit u.1) u.2.1, Fin.cons (carry u.1) u.2.2⟩
  invFun z := (joinBits (z.x 0) (z.y 0),Fin.tail z.x,Fin.tail z.y)
  left_inv := by
    rintro ⟨i,x,y⟩
    simp only [Fin.cons_zero,Fin.tail_cons,bits_inverse]
  right_inv := by
    rintro ⟨x,y⟩
    simp only [(join_inverse _ _).1,(join_inverse _ _).2,Fin.cons_self_tail]

theorem pack_mul (i j : ZMod 4) (x y : Pair d) :
    pack d (i,x) * pack d (j,y) =
      pack d (i+j,x.1+y.1,x.2+y.2+bit i • y.1) := by
  apply Extension.ext
  · change Fin.cons (bit i) x.1 + Fin.cons (bit j) y.1 =
      (Fin.cons (bit (i+j)) (x.1+y.1) : Vec (ZMod 2) (d+1))
    funext k
    cases k using Fin.cases with
    | zero => simp [bit_add]
    | succ k => simp
  · change Fin.cons (carry i) x.2 + Fin.cons (carry j) y.2 +
      (Fin.cons (bit i) x.1 : Vec (ZMod 2) (d+1)) 0 • Fin.cons (bit j) y.1 =
      (Fin.cons (carry (i+j)) (x.2+y.2+bit i • y.1) : Vec (ZMod 2) (d+1))
    funext k
    cases k using Fin.cases with
    | zero => simp [carry_add]
    | succ k => simp

def unramified : Multiplicative (ZMod 4) ≃* Extension (factor 0) where
  toFun i := pack 0 (i.toAdd,0)
  invFun x := Multiplicative.ofAdd ((pack 0).symm x).1
  left_inv i := by
    change Multiplicative.ofAdd ((pack 0).symm (pack 0 (i.toAdd,0))).1 = i
    rw [Equiv.symm_apply_apply]
    rfl
  right_inv x := by
    change pack 0 (((pack 0).symm x).1,0) = x
    apply (pack 0).symm.injective
    rw [Equiv.symm_apply_apply]
    exact Prod.ext rfl (Subsingleton.elim _ _)
  map_mul' i j := by
    change pack 0 (i.toAdd+j.toAdd,0) = pack 0 (i.toAdd,0) * pack 0 (j.toAdd,0)
    rw [pack_mul]
    exact congrArg (pack 0) (Prod.ext rfl (Subsingleton.elim _ _))

variable (N : Type) [Field N] [CharP N 2]

def coordinates (e : translations d N ≃+ Pair d) :
    (ZMod 4 × translations d N) ≃ Extension (factor d) :=
  (Equiv.prodCongr (Equiv.refl _) e.toEquiv).trans (pack d)

theorem orbit_coordinates (e : translations d N ≃+ Pair d)
    (he : ∀ x, e (frob d N x) = ((e x).1,(e x).2 + (e x).1))
    (i : ZMod 4) (y : translations d N) :
    e ((frob d N)^[i.val] y) = ((e y).1,(e y).2 + bit i • (e y).1) := by
  have aux (n : ℕ) :
      e ((frob d N)^[n] y) = ((e y).1,(e y).2 + (n : ZMod 2) • (e y).1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',he,ih,Nat.cast_succ,add_smul,one_smul]
      exact Prod.ext rfl (add_assoc _ _ _)
  exact aux i.val

theorem coordinates_mul (e : translations d N ≃+ Pair d)
    (he : ∀ x, e (frob d N x) = ((e x).1,(e x).2 + (e x).1))
    (i j : ZMod 4) (x y : translations d N) :
    coordinates d N e (i,x) * coordinates d N e (j,y) =
      coordinates d N e (i+j,x+(frob d N)^[i.val] y) := by
  change pack d (i,e x) * pack d (j,e y) = pack d (i+j,e (x+(frob d N)^[i.val] y))
  rw [pack_mul,map_add,orbit_coordinates d N e he]
  exact congrArg (pack d) (Prod.ext rfl (Prod.ext rfl (add_assoc _ _ _)))

theorem group_coordinates [Finite N] (hd : 0 < d) (hN : Nat.card N = (2^d)^4) :
    ∃ f : (ZMod 4 × translations d N) ≃ Extension (factor d),
      ∀ i j x y, f (i,x) * f (j,y) = f (i+j,x+(frob d N)^[i.val] y) := by
  obtain ⟨e,he⟩ := identify d N hd hN
  exact ⟨_,coordinates_mul d N e he⟩

end
end Ihara.Binary
