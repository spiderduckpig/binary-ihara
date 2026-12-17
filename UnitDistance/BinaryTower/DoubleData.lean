module

public import UnitDistance.BinaryTower.DoubleQuotient

@[expose] public section

/-! The two commuting embeddings respect degree, and the augmentation
survives the total-degree cutoff. -/
namespace UnitDistance.BinaryTower.Presentation
open Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Slope (Weights Anchors atScale)
open Slope.Weights (shiftLetters)

open scoped TensorProduct
namespace Double
variable {I : Type} {R : Type} [Ring R] [Algebra k R] {x : I → R}
    {L i j n : ℕ}

variable (hw : level x 0 = ⊤)
theorem left_mem {a : R} (ha : a ∈ level x i) : lft hw L a ∈ W hw L i :=
  image hw (simple ha (unit x) (Nat.le_refl _))

theorem right_mem {b : R} (hb : b ∈ level x i) : rgt hw L b ∈ W hw L i :=
  image hw (simple (unit x) hb (by omega))

theorem wf {y : ℕ → R} (g : Weights (fun n => (level x n).toAddSubgroup) y)
    (φ : R →ₐ[k] T hw L) (hf : ∀ a ∈ level x 1, φ a ∈ W hw L 1) :
    Weights (fun n => (W hw L n).toAddSubgroup) (φ ∘ y) where
  unit := by
    have h := left_mem hw (L:=L) (unit x)
    rw [map_one] at h; exact h
  anti := fun _ _ h => downW hw L h
  mul := fun ha hb => prod hw ha hb
  letters := fun i => hf _ (g.letters i)

theorem char (L : ℕ) {f : R →ₗ[k] k} (hf : level x 1 ≤ LinearMap.ker f) (hu : f 1 = 1) :
    CharP (T hw L) 2 := by
  obtain ⟨u,_,he⟩ := forms hw (i:=0) (j:=0) hf hf (Nat.zero_le L)
  let : Nontrivial (T hw L) := by
    refine ⟨1,0,fun h => ?_⟩
    have ht := he 1 1
    rw [map_one,h,zero_mul,map_zero,hu,mul_one] at ht
    exact zero_ne_one ht
  exact charP_of_injective_algebraMap (algebraMap k (T hw L)).injective 2

theorem aug {B : Set (Free I)} (hb : B ⊆ ↑(level (X : I → Free I) 1)) :
    ∃ f : AlgebraOf B →ₗ[k] k, level (gen B) 1 ≤ LinearMap.ker f ∧ f 1 = 1 := by
  have ht : level X 1 ≤ LinearMap.ker (coefficient ([] : List I)) :=
    coefficient_zero (by simp)
  obtain ⟨g,hg⟩ := descend_linear B _ ((ideal_bound B hb).trans ht)
  refine ⟨g,?_,?_⟩
  · rw [gen,← map_level]
    rintro _ ⟨z,hz,rfl⟩
    exact (hg z).trans (LinearMap.mem_ker.mp (ht hz))
  · have hv := hg (word X [])
    rw [read_word,ite_eq_left rfl,nil,map_one] at hv
    exact hv

end Double

end
end UnitDistance.BinaryTower.Presentation
