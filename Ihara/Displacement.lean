module

public import Ihara.InertialAction
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# A finite form of the last-break estimate

Choose a nonidentity automorphism with largest displacement order.
For a test element it moves, left translation by this automorphism
takes the stabilizer to a moving fibre without decreasing any weight.
Thus the sum on the stabilizer costs at most one extra moving fibre.
The argument can be repeated inside a stabilizer.
-/

namespace Ihara.Ram.Inertial
noncomputable section
set_option autoImplicit false
open OrderFn Finset
open scoped Classical

variable {E G : Type} [Field E] [Group G] {w : OrderFn E} (A : Inertial E G w)

def Deepest (t : G) : Prop := ∀ g, A.depth g ≤ A.depth t

def different [Fintype G] : ℚ := ∑ g, A.depth g

theorem different_nonneg [Fintype G] : 0 ≤ A.different :=
  sum_nonneg fun g _ => A.nonneg g

theorem test_deepest [Fintype G] {b : ℚ} (hb : 0 ≤ b)
    (h : ∀ t : G, t ≠ 1 → A.Deepest t → A.different ≤ b) : A.different ≤ b := by
  obtain ⟨t,_,ht⟩ := exists_max_image (univ : Finset G) A.depth univ_nonempty
  by_cases he : t = 1
  · subst t
    exact le_trans (sum_nonpos fun i _ => (ht i (mem_univ i)).trans_eq A.depth_one) hb
  exact h t he (fun g => ht g (mem_univ g))

variable {A} {t : G} {x : E} {s : Finset G} {b : ℚ} {d : ℕ}

theorem Deepest.fixed (ht : A.Deepest t) (hx : w.AtLeast 0 x) (hm : A.σ t x ≠ x)
    (hs : ∀ g ∈ s, A.σ g x = x) :
    ∑ g ∈ s, A.depth g ≤ w.v (x-A.σ t x) := by
  let u : G → G := fun g => t*g
  have hu : Function.Injective u := fun _ _ h => mul_left_cancel h
  have he (g : G) (h : g ∈ s) : A.σ (u g) x = A.σ t x := by
    rw [show u g = t*g from rfl,A.comp,hs g h]
  have h₁ : (∑ g ∈ s.image u, A.depth g) ≤ w.v (x-A.σ t x) := by
    refine (A.fibre _ hx (A.preserves t hx) ?_).le (sub_ne_zero.mpr hm.symm)
    intro g hg
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
    exact he i hi
  rw [sum_image hu.injOn] at h₁
  refine (sum_le_sum ?_).trans h₁
  intro g hg
  have hn : u g ≠ 1 := fun h => hm (by rw [← he g hg,h,A.identity])
  exact (min_eq_right (ht g)) ▸ A.min_depth t g hn

/-- The number of possible images and a common bound on the
order of the difference of two distinct images. -/
structure Control (A : Inertial E G w) (s : Finset G) (x : E) (d : ℕ) (b : ℚ) : Prop where
  regular : w.AtLeast 0 x
  card : (s.image (fun g => A.σ g x)).card ≤ d
  nonneg : 0 ≤ b
  moves : ∀ g ∈ s, A.σ g x ≠ x → w.v (x-A.σ g x) ≤ b

namespace Control

theorem moving_fibre (h : A.Control s x d b) {r : Finset G} (hr : r ⊆ s)
    (y : E) (hy : y ≠ x) (f : ∀ g ∈ r, A.σ g x = y) :
    ∑ g ∈ r, A.depth g ≤ b := by
  rcases r.eq_empty_or_nonempty with he|⟨g,hg⟩
  · simpa [he] using h.nonneg
  have hv := A.preserves g h.regular
  have hu := h.moves g (hr hg) (by rwa [f g hg])
  rw [f g hg] at hv hu
  exact ((A.fibre r h.regular hv f).le (sub_ne_zero.mpr hy.symm)).trans hu

theorem fibres {r : Finset G} (hb : 0 ≤ b)
    (h : (r.image (fun g => A.σ g x)).card ≤ d)
    (hf : ∀ y : E, ∀ a : Finset G, a ⊆ r → (∀ g ∈ a, A.σ g x = y) →
      ∑ g ∈ a, A.depth g ≤ b) :
    ∑ g ∈ r, A.depth g ≤ d*b := by
  let u (g : G) := A.σ g x
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem u hi) A.depth]
  refine (sum_le_sum (g := fun _ => b) ?_).trans ?_
  · exact fun y _ => hf y _ (filter_subset _ _) fun g hg => (mem_filter.mp hg).2
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hb

theorem total (h : A.Control s x d b) (ht : A.Deepest t) (hts : t ∈ s) (hm : A.σ t x ≠ x) :
    ∑ g ∈ s, A.depth g ≤ d*b := by
  apply fibres h.nonneg h.card
  intro y a ha hf
  by_cases he : y = x
  · subst y
    exact (ht.fixed h.regular hm hf).trans (h.moves t hts hm)
  exact h.moving_fibre ha y he hf

theorem moving (h : A.Control s x d b) (hs : 1 ∈ s) :
    ∑ g ∈ s with A.σ g x ≠ x, A.depth g ≤ (↑(d-1 : ℕ) : ℚ)*b := by
  let u (g : G) := A.σ g x
  let r := s.filter fun g => A.σ g x ≠ x
  have hm : x ∈ s.image u := mem_image.mpr ⟨1,hs,A.identity x⟩
  have hr : r.image u ⊆ (s.image u).erase x := by
    intro y hy
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    exact mem_erase.mpr ⟨(mem_filter.mp hg).2,mem_image_of_mem _ (mem_filter.mp hg).1⟩
  have hc := card_le_card hr
  rw [card_erase_of_mem hm] at hc
  have hcard : (r.image u).card ≤ d-1 := hc.trans (Nat.sub_le_sub_right h.card 1)
  apply fibres h.nonneg hcard
  intro y a ha hf
  rcases a.eq_empty_or_nonempty with he|⟨g,hg⟩
  · simpa [he] using h.nonneg
  exact h.moving_fibre (ha.trans (filter_subset _ _)) y
    (by rw [← hf g hg]; exact (mem_filter.mp (ha hg)).2) hf

theorem step (h : A.Control s x d b) (hs : 1 ∈ s) {r : ℚ}
    (hfix : ∑ g ∈ s with A.σ g x = x, A.depth g ≤ r) :
    ∑ g ∈ s, A.depth g ≤ (↑(d-1 : ℕ) : ℚ)*b + r := by
  have he := add_le_add (h.moving hs) hfix
  rw [add_comm (∑ g ∈ s with A.σ g x ≠ x, A.depth g),sum_filter_add_sum_filter_not] at he
  exact he

end Control
end
end Ihara.Ram.Inertial
