module

public import UnitDistance.BinaryTower.FirstSpan

@[expose] public section

/-! Evaluate a vector of scalar coordinates in an arbitrary algebra.
The formulas use a binary basis. Additive maps suffice throughout. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable {R : Type*} [Ring R] {I : Type*} [Fintype I]

structure Frame (I R : Type*) [Fintype I] [Ring R] where
  vec : I → R
  read : I → R →+ k
  expand : ∀ x : R, (∑ i, if read i x = 1 then vec i else 0) = x

theorem binary (x : k) : x = 0 ∨ x = 1 :=
  (by decide +kernel : ∀ z : k, z = 0 ∨ z = 1) x

def frame [Module k R] (b : Module.Basis I k R) : Frame I R where
  vec := b
  read i := (b.coord i).toAddMonoidHom
  expand x := by
    apply Eq.trans _ (b.sum_repr x)
    apply sum_congr rfl
    intro i _
    change (if b.repr x i = 1 then b i else 0) = b.repr x i • b i
    rcases binary (b.repr x i) with h|h <;> simp [h]

namespace Frame

variable (b : Frame I R)

theorem dual (f : R →+ k) :
    f = ∑ i, if f (b.vec i) = 1 then b.read i else 0 := by
  apply AddMonoidHom.ext
  intro x
  rw [AddMonoidHom.finsetSum_apply]
  conv => lhs; rw [← b.expand x,map_sum]
  apply sum_congr rfl
  intro i _
  rcases binary (f (b.vec i)) with h|h <;> rcases binary (b.read i x) with e|e <;> simp [h,e]

variable {M A : Type*} [Field M] [Ring A] [Algebra M A]
    (p : (R →+ k) →+ M) (ι : R →+ A)

def pack : A := ∑ i, p (b.read i) • ι (b.vec i)

def pull (a : R →+ R) : (R →+ k) →+ M where
  toFun f := p (f.comp a)
  map_zero' := by change p 0 = 0; rw [map_zero]
  map_add' f g := by change p (f.comp a + g.comp a) = _; rw [map_add]

theorem natural (a : R →+ R) :
    b.pack (pull p a) ι = b.pack p (ι.comp a) := by
  have he (i : I) :
      (pull p a) (b.read i) = ∑ j, if b.read i (a (b.vec j)) = 1 then p (b.read j) else 0 := by
    change p ((b.read i).comp a) = _
    rw [b.dual ((b.read i).comp a),map_sum]
    apply sum_congr rfl
    intro j _
    simp only [AddMonoidHom.comp_apply]
    split <;> simp
  unfold pack
  simp only [he,sum_smul,ite_smul,zero_smul,AddMonoidHom.comp_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv => rhs; rw [← b.expand (a (b.vec j)),map_sum,smul_sum]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem push_left (j : R →+* A) (r : R) :
    b.pack (pull p (AddMonoidHom.mulLeft r)) j.toAddMonoidHom =
      j r * b.pack p j.toAddMonoidHom := by
  rw [natural,pack,pack,mul_sum]
  apply sum_congr rfl
  intro i _
  change p _ • j (r * b.vec i) = j r * (p _ • j (b.vec i))
  rw [map_mul,mul_smul_comm]

end Frame
end
end UnitDistance.BinaryTower.Slope.Coordinates
