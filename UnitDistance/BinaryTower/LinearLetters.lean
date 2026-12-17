module

public import UnitDistance.BinaryTower.FinitePresentation

@[expose] public section

/-! Every functional on the free algebra vanishing on the ideal descends.
Quadratic presentations therefore preserve all the degree-one letters. -/
namespace UnitDistance.BinaryTower.Presentation
open Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

variable {I : Type} (B : Set (Free I))

theorem descend_linear (f : Free I →ₗ[k] k) (hf : ideal B ≤ LinearMap.ker f) :
    ∃ g : AlgebraOf B →ₗ[k] k, ∀ z, g (project B z) = f z := by
  choose s hs using onto B
  let g := f ∘ s
  have h (z : Free I) : g (project B z) = f z := by
    have he := LinearMap.mem_ker.mp (hf ((relation B).mp (hs (project B z))))
    rw [map_sub,sub_eq_zero] at he
    exact he
  refine ⟨{ toFun := g, map_add' := ?_, map_smul' := ?_ },h⟩
  · intro x y
    obtain ⟨a,rfl⟩ := onto B x
    obtain ⟨b,rfl⟩ := onto B y
    rw [← map_add,h,h,h,map_add]
  · intro c x
    obtain ⟨a,rfl⟩ := onto B x
    rw [← map_smul,h,h,map_smul]; rfl

theorem distinct (hb : B ⊆ ↑(level (X : I → Free I) 2)) (i : I) :
    ∃ g : AlgebraOf B →ₗ[k] k, level (gen B) 2 ≤ LinearMap.ker g ∧
      g 1 = 0 ∧ ∀ j, g (gen B j) = if j=i then 1 else 0 := by
  have ht : level X 2 ≤ LinearMap.ker (coefficient [i]) := coefficient_zero (by simp)
  obtain ⟨g,hg⟩ := descend_linear B _ ((ideal_bound B hb).trans ht)
  refine ⟨g,?_,?_,?_⟩
  · rw [gen,← map_level]
    rintro _ ⟨x,hx,rfl⟩
    exact (hg x).trans (LinearMap.mem_ker.mp (ht hx))
  · have hu := hg (word X [])
    rw [nil,map_one] at hu
    exact hu.trans (by simpa using read_word [i] [])
  · intro j
    have hu := hg (word X [j])
    rw [read_word] at hu
    simpa [gen,eq_comm] using hu

end
end UnitDistance.BinaryTower.Presentation
