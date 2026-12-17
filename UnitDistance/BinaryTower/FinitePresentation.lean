module

public import UnitDistance.BinaryTower.PresentedRing
public import Mathlib.Data.Fintype.Vector

@[expose] public section

/-! Finiteness, generation in every degree, and the linear functionals
on the degree-one letters of a presentation with no linear relators. -/
namespace UnitDistance.BinaryTower.Presentation
open Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

variable {I : Type} {R : Type} [Ring R] [Algebra k R] {n : ℕ}

theorem finite [Finite I] (x : I → R)
    (hw : level x 0 = ⊤) (hn : level x n = ⊥) : Finite R := by
  let T := Σ i : Fin n, List.Vector I i.val
  let S := Set.range fun t : T => word x t.2.val
  have hs : Submodule.span k S = ⊤ := by
    apply top_unique
    rw [← hw]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,_,rfl⟩
    by_cases hl : u.length < n
    · exact Submodule.subset_span ⟨⟨⟨u.length,hl⟩,⟨u,rfl⟩⟩,rfl⟩
    have ht := depth x (le_of_not_gt hl)
    rw [hn] at ht
    change word x u = 0 at ht
    rw [ht]; exact Submodule.zero_mem _
  have h : Module.Finite k (Submodule.span k S) := Module.Finite.span_of_finite k (Set.finite_range _)
  rw [hs] at h
  let : Module.Finite k R := Module.Finite.of_surjective
    (Submodule.topEquiv (R:=k) (M:=R)).toLinearMap (Submodule.topEquiv (R:=k) (M:=R)).surjective
  exact Module.finite_of_finite k

theorem graded (x : I → R) (n : ℕ) :
    (level x n).toAddSubgroup ≤ AddSubgroup.closure (word x '' {l | l.length = n}) ⊔
      (level x (n+1)).toAddSubgroup := by
  intro v hv
  change v ∈ level x n at hv
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l,hl,rfl⟩ := hz
    change n ≤ l.length at hl
    rcases hl.eq_or_lt with he | he
    · exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure ⟨l,he.symm,rfl⟩)
    · exact AddSubgroup.mem_sup_right (depth x he)
  | zero => exact AddSubgroup.zero_mem _
  | add x y _ _ hx hy => exact AddSubgroup.add_mem _ hx hy
  | smul c x _ hx =>
    have hc : c = 0 ∨ c = 1 := (by decide : ∀ c : k, c = 0 ∨ c = 1) c
    rcases hc with rfl | rfl
    · rw [zero_smul]; exact AddSubgroup.zero_mem _
    · rwa [one_smul]

variable (B : Set (Free I))

theorem truncated (hn : ↑(level (X : I → Free I) n) ⊆ B) :
    level (gen B) n = ⊥ := by
  apply bot_unique
  rw [gen,← map_level]
  rintro _ ⟨a,ha,rfl⟩
  exact vanishes B (hn ha)

theorem finite_quotient [Finite I] (hn : ↑(level (X : I → Free I) n) ⊆ B) :
    Finite (AlgebraOf B) :=
  finite _ (whole B) (truncated B hn)

def coefficient (l : List I) : Free I →ₗ[k] k :=
  (Finsupp.lapply (FreeMonoid.ofList l)).comp (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem read_word (l u : List I) :
    coefficient l (word X u) = if l=u then 1 else 0 := by
  rw [monomial]
  simp [coefficient,Finsupp.single_apply,eq_comm]

theorem coefficient_zero {l : List I} (hl : l.length < n) :
    level X n ≤ LinearMap.ker (coefficient l) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [read_word,ite_eq_right]
  exact fun he => hl.not_ge (he.symm ▸ hu)

theorem nontrivial (hb : B ⊆ ↑(level (X : I → Free I) 1)) : Nontrivial (AlgebraOf B) := by
  refine ⟨1,0,fun he => ?_⟩
  have ht := (kernel B).mp ((map_one (project B)).trans he)
  have hu : coefficient ([] : List I) (word X []) = 0 :=
    LinearMap.mem_ker.mp (coefficient_zero (n:=1) (by simp) (ideal_bound B hb ht))
  rw [read_word,ite_eq_left rfl] at hu
  exact one_ne_zero hu

theorem char (hb : B ⊆ ↑(level (X : I → Free I) 1)) : CharP (AlgebraOf B) 2 := by
  let := nontrivial B hb
  exact charP_of_injective_algebraMap (algebraMap k (AlgebraOf B)).injective 2

end
end UnitDistance.BinaryTower.Presentation
