module

public import Ihara.InterpolationOrder
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-!
# An inertia action and displacement of integral elements

Successive digits in a uniformizer can be taken fixed by inertia.
The estimate on a fibre works for an arbitrary intermediate field.
It requires neither normality of the field nor a choice of its uniformizer.
-/

namespace Ihara.Ram
noncomputable section
set_option autoImplicit false
open OrderFn

structure Inertial (E G : Type) [Field E] [Group G] (w : OrderFn E) where
  σ : G →* RingAut E
  inj : Function.Injective σ
  iso : ∀ g x, w.v (σ g x) = w.v x
  π : E
  pos : 0 < w.v π
  digit : ∀ x, w.AtLeast 0 x → ∃ a y, w.AtLeast 0 a ∧ w.AtLeast 0 y ∧
    (∀ g, σ g a = a) ∧ x = a + π*y

namespace Inertial

variable {E G : Type} [Field E] [Group G] {w : OrderFn E} (A : Inertial E G w)

@[simp] theorem identity (x : E) : A.σ 1 x = x := by rw [map_one]; rfl

theorem comp (g h : G) (x : E) : A.σ (g*h) x = A.σ g (A.σ h x) := by rw [map_mul]; rfl

theorem preserves (g : G) {x : E} {r : ℚ} (h : w.AtLeast r x) :
    w.AtLeast r (A.σ g x) := by
  rcases h with rfl|h
  · exact Or.inl (map_zero _)
  · exact Or.inr (by rw [A.iso]; exact h)

theorem regular (g : G) : w.AtLeast 0 (A.σ g A.π) :=
  A.preserves g (Or.inr A.pos.le)

theorem digits (n : ℕ) (x : E) (hx : w.AtLeast 0 x) :
    ∃ p, w.IntegralPoly p ∧ ∀ g, w.AtLeast (n*w.v A.π) (A.σ g x - p (A.σ g A.π)) := by
  induction n generalizing x with
  | zero =>
    refine ⟨_,.const 0 (w.zero_bound 0),fun g => ?_⟩
    simpa using A.preserves g hx
  | succ n ih =>
    obtain ⟨a,y,ha,hy,ha',rfl⟩ := A.digit x hx
    obtain ⟨p,hp,hp'⟩ := ih y hy
    refine ⟨_,(.add (.const a ha) (.mul .var hp)),fun g => ?_⟩
    have hg := (w.exact_bound (A.σ g A.π)).mul (hp' g)
    rw [A.iso] at hg
    change w.AtLeast _ (A.σ g (a + A.π*y) - (a + A.σ g A.π * p (A.σ g A.π)))
    rw [map_add,map_mul,ha',add_sub_add_left_eq_sub,← mul_sub,Nat.cast_succ,add_mul,one_mul,
      add_comm _ (w.v A.π)]
    exact hg

theorem approx (c : ℚ) (x : E) (hx : w.AtLeast 0 x) :
    ∃ p, w.IntegralPoly p ∧ ∀ g, w.AtLeast c (A.σ g x - p (A.σ g A.π)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (c / w.v A.π)
  obtain ⟨p,hp,h⟩ := A.digits n x hx
  exact ⟨p,hp,fun g => (h g).mono ((div_lt_iff₀ A.pos).mp hn).le⟩

theorem separate {g h : G} (he : A.σ g A.π = A.σ h A.π) {x : E} (hx : w.AtLeast 0 x) :
    A.σ g x = A.σ h x := by
  by_contra hn
  obtain ⟨p,_,hp⟩ := A.approx (w.v (A.σ g x - A.σ h x)+1) x hx
  have hg := hp g
  rw [he] at hg
  exact (lt_add_one _).not_ge ((hg.trans (hp h).swap).le (sub_ne_zero.mpr hn))

theorem distinct : Function.Injective (fun g => A.σ g A.π) := by
  intro g h he
  apply A.inj
  ext x
  by_cases hx : 0 ≤ w.v x
  · exact A.separate he (Or.inr hx)
  have hi := A.separate he (x := x⁻¹) (Or.inr (by rw [w.inv]; linarith))
  simpa using hi

def depth (g : G) := w.v (A.π - A.σ g A.π)

@[simp] theorem depth_one : A.depth 1 = 0 := by simp [depth,w.zero]

theorem nonneg (g : G) : 0 ≤ A.depth g :=
  w.atLeast_zero.mp ((show w.AtLeast 0 A.π from Or.inr A.pos.le).sub (A.regular g))

theorem min_depth (g h : G) (hn : g*h ≠ 1) :
    min (A.depth g) (A.depth h) ≤ A.depth (g*h) := by
  have he : A.π - A.σ (g*h) A.π ≠ 0 := sub_ne_zero.mpr fun he' =>
    hn (A.distinct (he'.symm.trans (A.identity _).symm))
  have hh := A.preserves g (w.exact_bound (A.π - A.σ h A.π))
  rw [map_sub,← A.comp] at hh
  exact (((w.exact_bound _).mono (min_le_left _ _)).trans
    (hh.mono (min_le_right _ _))).le he

/-- The displacements at the uniformizer add on any set of elements
taking a fixed integral element to the same value. -/
theorem fibre (s : Finset G) {x y : E} (hx : w.AtLeast 0 x) (hy : w.AtLeast 0 y)
    (h : ∀ g ∈ s, A.σ g x = y) :
    w.AtLeast (∑ g ∈ s, A.depth g) (x-y) := by
  let d := ∑ g ∈ s, A.depth g
  obtain ⟨c,hc⟩ := w.interpolation (fun g => A.σ g A.π) A.π (Or.inr A.pos.le)
    s (fun g _ => A.regular g) A.distinct.injOn
  obtain ⟨p,hp,hp'⟩ := A.approx (max c d) x hx
  have h₁ : w.AtLeast d (p A.π - y) := by
    apply hc _ (hp.sub_const hy)
    intro g hg
    have h₂ := (hp' g).swap.mono (le_max_left _ _)
    rwa [h g hg] at h₂
  have h₀ := (hp' 1).mono (le_max_right _ _)
  rw [A.identity,A.identity] at h₀
  exact h₀.trans h₁

end Inertial
end
end Ihara.Ram
