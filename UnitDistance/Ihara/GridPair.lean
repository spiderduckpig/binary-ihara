module

public import UnitDistance.Ihara.CoefficientField
public import UnitDistance.Ihara.LineEuler

@[expose] public section

/-!
# Change of integral lattice at a ramified prime

The two presentations have z = c + y/l. Here y is a new uniformizer,
l and c belong to the old field, and the square of the value of y is
the old uniformizer value.
-/
namespace UnitDistance.Ihara.Seed
open Local Line
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {M E F Γ Δ : Type} [AddCommGroup M] [Module k M] [Field E] [Algebra k E]
  [Field F] [Algebra F E] [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
  {ν : Valuation E Γ} {μ : Valuation E Δ} {f : M →ₗ[k] E} {S : IntermediateField F E}
  {p y l z : E}

def Grid (ν : Valuation E Γ) (f : M →ₗ[k] E) (p : E) : Prop :=
  ∀ a, OnGrid ν (ν p) (f a)

structure Translation (S : IntermediateField F E) (z y l : E) : Prop where
  scale : l ∈ S
  shift : z-y/l ∈ S

namespace Translation
variable (τ : Translation S z y l) (h : Coords f S)
  (g : Grid ν f p) (u : Step ν y (ν p))

theorem identity (a b : E) :
    a+b*z = (a+b*(z-y/l)) + (b/l)*y := by ring

include τ h g u

theorem pair (a b : M) :
    ν (f a + f b * z) ≤ 1 ↔ ν (f a + f b * (z-y/l)) ≤ 1 ∧ ν (f b / l) ≤ 1 := by
  have hi (x : E) (hx : x ∈ S) : OnGrid ν (ν y ^ 2) x := by
    obtain ⟨c,rfl⟩ := h.rep hx
    rw [u.sq]
    exact g c
  rw [identity (y:=y) (l:=l)]
  exact regular_pair u.pos u.small
    (hi _ (add_mem (h.mem _) (mul_mem (h.mem _) τ.shift))) (hi _ (div_mem (h.mem _) τ.scale))

theorem grid : Grid ν (row f z) y := by
  rintro ⟨a,b⟩
  have hi (x : E) (hx : x ∈ S) : OnGrid ν (ν y ^ 2) x := by
    obtain ⟨c,rfl⟩ := h.rep hx
    rw [u.sq]
    exact g c
  change OnGrid ν (ν y) (f a+f b*z)
  rw [identity (y:=y) (l:=l)]
  exact odd_grid u.pos u.small
    (hi _ (add_mem (h.mem _) (mul_mem (h.mem _) τ.shift))) (hi _ (div_mem (h.mem _) τ.scale))

theorem agree (g' : Grid μ f p) (u' : Step μ y (μ p))
    (h₀ : ∀ v, ν (f v) ≤ 1 ↔ μ (f v) ≤ 1) (q : M × M) :
    ν (row f z q) ≤ 1 ↔ μ (row f z q) ≤ 1 := by
  have hi (x : E) (hx : x ∈ S) : ν x ≤ 1 ↔ μ x ≤ 1 := by
    obtain ⟨v,rfl⟩ := h.rep hx
    exact h₀ v
  change ν (f q.1+f q.2*z) ≤ 1 ↔ μ (f q.1+f q.2*z) ≤ 1
  rw [τ.pair h g u,τ.pair h g' u']
  exact and_congr (hi _ (add_mem (h.mem _) (mul_mem (h.mem _) τ.shift)))
    (hi _ (div_mem (h.mem _) τ.scale))

end Translation

end
end UnitDistance.Ihara.Seed
