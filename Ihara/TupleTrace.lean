module

public import Ihara.TraceBound
public import Ihara.Tuples

@[expose] public section

/-!
# Trace tests on the algebra of equivariant tuples

At a slot x and for an integral scalar a, use the tuple obtained by
summing g(a) on each fibre of g ↦ g x. Pairing with any equivariant
tuple z gives the full trace of a z(x), even for nonfaithful actions.
-/

namespace Ihara.Tuples
noncomputable section
set_option autoImplicit false
open Ram Ram.OrderFn Finset
open scoped Classical

variable {F L G X : Type} [Field F] [Field L] [Algebra F L] [Group G] [MulAction G X]
    [FiniteDimensional F L] (r : Gal(L/F) →* G) (x : X) (a : L)

def orbitSum (y : X) : L :=
  ∑ g : Gal(L/F), if r g • x = y then g a else 0

theorem orbit_action (h : Gal(L/F)) (y : X) :
    h (orbitSum r x a y) = orbitSum r x a (r h • y) := by
  unfold orbitSum
  rw [map_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft h)
  intro g
  change h (if r g • x = y then g a else 0) =
    if r (h*g) • x = r h • y then h (g a) else 0
  simp only [map_mul,mul_smul,(MulAction.injective (r h)).eq_iff]
  split <;> simp

def testTuple : space r X where
  val := orbitSum r x a
  property := orbit_action r x a

variable {w : OrderFn L}

theorem orbit_regular (hv : ∀ (g : Gal(L/F)) a, w.v (g a) = w.v a)
    (ha : w.AtLeast 0 a) (y : X) : w.AtLeast 0 (testTuple r x a |>.val y) := by
  apply AtLeast.sum
  intro g _
  split
  · apply w.atLeast_zero.mpr
    rw [hv]
    exact w.atLeast_zero.mp ha
  · exact w.zero_bound _

variable [Fintype X]

theorem orbit_pair (z : space r X) :
    ∑ y, z.val y * (testTuple r x a).val y = ∑ g : Gal(L/F), g (z.val x*a) := by
  change ∑ y, z.val y * (∑ g : Gal(L/F), if r g • x = y then g a else 0) = _
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  rw [map_mul,action r X]
  simp

theorem dual_bound {b : ℚ} (hv : ∀ (g : Gal(L/F)) a, w.v (g a) = w.v a)
    (hb : TraceBound F w b) (z : space r X)
    (hz : ∀ u : space r X, (∀ y, w.AtLeast 0 (u.val y)) →
      w.AtLeast 0 (∑ y, z.val y * u.val y)) :
    w.AtLeast (-b) (z.val x) := by
  apply hb
  intro a ha
  rw [← orbit_pair r x a z]
  exact hz _ (orbit_regular r x a hv ha)

end
end Ihara.Tuples
