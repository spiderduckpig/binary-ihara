module

public import UnitDistance.BinaryTower.TenGrowth
public import UnitDistance.BinaryTower.WordPowers

@[expose] public section

/-! Count the span of a matrix representation modulo any subspace that
contains the image of the indicated augmentation power. -/
namespace UnitDistance.BinaryTower.Presentation
open Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

open GroupAugmentation
variable {P E A : Type} [Group P] [Field E] [Ring A] [Algebra E A] (π : P →* A)

def closure {E : Type} [Field E] [Algebra E A] : Subalgebra E A :=
  (MonoidAlgebra.lift E A P π).range

theorem base (E : Type) [Field E] [Algebra E A] (π : P →* A) (g : P) :
    π g ∈ closure (E:=E) π := by
  exact ⟨MonoidAlgebra.single g 1,by simp⟩

theorem in_span (E : Type) [Field E] [Algebra E A] (π : P →* A) :
    (closure (E:=E) π).toSubmodule ≤ Submodule.span E (Set.range π) := by
  rintro _ ⟨x,rfl⟩
  change MonoidAlgebra.lift E A P π x ∈ Submodule.span E (Set.range π)
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | single g c =>
    rw [MonoidAlgebra.lift_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g,rfl⟩)

variable [Algebra k A]

def binaryImage := MonoidAlgebra.lift k A P π

theorem on_generator (g : P) : binaryImage π (delta k g) = π g := by
  simp [binaryImage,delta]

theorem span_bound [Fintype P] (U : Submodule E A) (n : ℕ)
    (hu : ∀ a ∈ power k P n, binaryImage π a ∈ U) :
    finrank E (((closure (E:=E) π).toSubmodule).map U.mkQ) ≤
      finrank k (GroupAugmentation.A k P) - finrank k (power k P n) := by
  obtain ⟨d,b,hd,_,hb⟩ := TenGrowth.representatives ⊤ (power k P n) le_top
  rw [finrank_top] at hd
  let v := fun i => U.mkQ (binaryImage π (b i))
  let S := Submodule.span E (Set.range v)
  have hv {a : GroupAugmentation.A k P} (ha : a ∈ Submodule.span k (Set.range b)) :
      U.mkQ (binaryImage π a) ∈ S := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add,map_add]; exact S.add_mem hx hy
    | smul c x _ hx =>
      rcases (by decide : ∀ c : k, c=0 ∨ c=1) c with rfl|rfl
      · simp
      · rwa [one_smul]
  have hs : (closure (E:=E) π).toSubmodule.map U.mkQ ≤ S := by
    apply Submodule.map_le_iff_le_comap.mpr
    refine (in_span E π).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨g,rfl⟩
    obtain ⟨a,ha,c,hc,he⟩ := Submodule.mem_sup.mp (hb (show delta k g ∈ (⊤ : Submodule k (GroupAugmentation.A k P)) by trivial))
    change U.mkQ (π g) ∈ S
    rw [← on_generator,← he,map_add,map_add,show U.mkQ (binaryImage π c) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr (hu c hc),add_zero]
    exact hv ha
  let : Module.Finite E S := Module.Finite.span_of_finite E (Set.finite_range _)
  have hh := finrank_range_le_card (R:=E) v
  rw [Fintype.card_fin] at hh
  exact (Submodule.finrank_mono hs).trans (hh.trans_eq (Nat.eq_sub_of_add_eq hd))

end
end UnitDistance.BinaryTower.Presentation
