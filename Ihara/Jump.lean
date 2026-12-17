module

public import Ihara.Linear
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Pi
public import Mathlib.RingTheory.Finiteness.Finsupp

@[expose] public section

/-!
# Finite jumps between subspaces

The ambient space may have infinite dimension. Finiteness is required only
of the subquotients whose dimensions enter the index.
-/

namespace Ihara.Index

open Module LinearMap
noncomputable section
set_option autoImplicit false

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {A B C : Submodule k V} {n m : ℕ}

/-- The image of the upper space in the quotient by the lower. -/
abbrev Gap (A B : Submodule k V) := B.map A.mkQ

def project (A B : Submodule k V) : B →ₗ[k] Gap A B :=
  (A.mkQ.comp B.subtype).codRestrict _ fun x => ⟨x.val, x.property, rfl⟩

theorem project_surj (A B : Submodule k V) : Function.Surjective (project A B) := by
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

@[simp] theorem project_eq_zero (x : B) : project A B x = 0 ↔ x.val ∈ A := by
  rw [← Subtype.val_inj]
  exact Submodule.Quotient.mk_eq_zero _

/-- The quotient determined by any realization of a given kernel. -/
def projectEquiv (f : B →ₗ[k] W) (hf : Function.Surjective f)
    (hk : ∀ x, f x = 0 ↔ x.val ∈ A) : Gap A B ≃ₗ[k] W :=
  (quotKerEquivOfSurjective _ (project_surj A B)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by ext x; simp [hk]) ≪≫ₗ
    quotKerEquivOfSurjective f hf

structure Jump (A B : Submodule k V) (n : ℕ) : Prop where
  le : A ≤ B
  finite : FiniteDimensional k (Gap A B)
  dim : finrank k (Gap A B) = n

namespace Jump

theorem realize (h : A ≤ B) (f : B →ₗ[k] W) (hf : Function.Surjective f)
    (hk : ∀ x, f x = 0 ↔ x.val ∈ A) [FiniteDimensional k W] (hd : finrank k W = n) :
    Jump A B n := by
  let e := projectEquiv f hf hk
  exact ⟨h, .of_injective e.toLinearMap e.injective, e.finrank_eq.trans hd⟩

theorem refl (A : Submodule k V) : Jump A A 0 := by
  refine ⟨le_rfl, ?_, ?_⟩ <;> unfold Gap <;> rw [A.mkQ_map_self]
  · infer_instance
  · simp

theorem unique (h : Jump A B n) (g : Jump A B m) : n = m := h.dim.symm.trans g.dim

theorem inter (h : Jump A B n) (hc : C ≤ B) :
    ∃ m ≤ n, Jump (A ⊓ C) C m := by
  have := h.finite
  have hh : Gap A C ≤ Gap A B := Submodule.map_mono hc
  have := Submodule.finiteDimensional_of_le hh
  exact ⟨finrank k (Gap A C), h.dim ▸ Submodule.finrank_mono hh,
    realize inf_le_right (project A C) (project_surj A C)
      (fun x => by simp [x.property]) rfl⟩

private theorem nested (h : A ≤ B) (g : B ≤ C) :
    ∃ f : Gap A C →ₗ[k] Gap B C, Function.Surjective f ∧
      Nonempty (f.ker ≃ₗ[k] Gap A B) := by
  let p := A.mapQ B LinearMap.id h
  let f : Gap A C →ₗ[k] Gap B C :=
    (p.comp (Gap A C).subtype).codRestrict _ (by
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩)
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨_, x, hx, rfl⟩, rfl⟩
  · have hk : f.ker = (Gap A B).comap (Gap A C).subtype := by
      have hp : p.ker = Gap A B := Submodule.ker_mapQ A B _ _
      rw [← hp]
      ext x
      exact Subtype.val_inj.symm
    rw [hk]
    exact ⟨Submodule.comapSubtypeEquivOfLe (Submodule.map_mono g)⟩

theorem trans (h : Jump A B n) (g : Jump B C m) : Jump A C (n + m) := by
  obtain ⟨f, hf, ⟨e⟩⟩ := nested h.le g.le
  have := h.finite
  have := g.finite
  have : FiniteDimensional k f.ker := .of_injective e.toLinearMap e.injective
  let d := f.quotKerEquivOfSurjective hf
  have : FiniteDimensional k (Gap A C ⧸ f.ker) := .of_injective d.toLinearMap d.injective
  have := Module.Finite.of_submodule_quotient f.ker
  refine ⟨h.le.trans g.le, inferInstance, ?_⟩
  rw [← f.finrank_range_add_finrank_ker, range_eq_top.mpr hf, finrank_top,
    e.finrank_eq, g.dim, h.dim, add_comm]

theorem split (j : Jump A C n) (h : A ≤ B) (g : B ≤ C) :
    ∃ a b, Jump A B a ∧ Jump B C b ∧ a + b = n := by
  obtain ⟨f, hf, -⟩ := nested h g
  have := j.finite
  have ja : Jump A B (finrank k (Gap A B)) :=
    ⟨h, Submodule.finiteDimensional_of_le (Submodule.map_mono g), rfl⟩
  have jb : Jump B C (finrank k (Gap B C)) :=
    ⟨g, .of_surjective f hf, rfl⟩
  exact ⟨_, _, ja, jb, (ja.trans jb).unique j⟩

theorem comap (h : Jump A B n) (f : W →ₗ[k] V) (hf : Function.Surjective f) :
    Jump (A.comap f) (B.comap f) n := by
  have := h.finite
  let a : B.comap f →ₗ[k] B := f.restrict (show B.comap f ≤ B.comap f from le_rfl)
  apply realize (Submodule.comap_mono h.le) ((project A B).comp a) _ _ h.dim
  · apply (project_surj A B).comp
    rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := hf x
    exact ⟨⟨y,hx⟩,rfl⟩
  · intro x
    exact project_eq_zero (a x)

theorem restrict {k₀ : Type*} [Field k₀] [Algebra k₀ k]
    [Module k₀ V] [IsScalarTower k₀ k V] [FiniteDimensional k₀ k] (h : Jump A B n) :
    Jump (A.restrictScalars k₀) (B.restrictScalars k₀) (finrank k₀ k * n) := by
  have := h.finite
  have : FiniteDimensional k₀ (Gap A B) := Module.Finite.trans k _
  apply realize (show A.restrictScalars k₀ ≤ B.restrictScalars k₀ from h.le)
    (W := ↥(Gap A B)) ((project A B).restrictScalars k₀) (project_surj A B)
    (fun x => project_eq_zero (A := A) (B := B) x)
  exact (Module.finrank_mul_finrank k₀ k (Gap A B)).symm.trans (congrArg _ h.dim)

theorem pi {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    {P Q : (i : ι) → Submodule k (M i)} {n : ι → ℕ} (h : ∀ i, Jump (P i) (Q i) (n i)) :
    Jump (Submodule.pi Set.univ P) (Submodule.pi Set.univ Q) (∑ i, n i) := by
  have : ∀ i, FiniteDimensional k (Gap (P i) (Q i)) := fun i => (h i).finite
  let f : (Submodule.pi Set.univ Q) →ₗ[k] (∀ i, Gap (P i) (Q i)) :=
    { toFun := fun x i => project _ (Q i) ⟨x.val i, x.property i (Set.mem_univ _)⟩
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl }
  refine realize (fun x hx i hi => (h i).le (hx i hi)) f ?_ ?_ ?_
  · intro y
    choose z hz using fun i => project_surj (P i) (Q i) (y i)
    exact ⟨⟨fun i => (z i).val, fun i _ => (z i).property⟩, funext hz⟩
  · intro x
    simp [f, funext_iff, Submodule.mem_pi]
  · rw [finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => (h i).dim

end Jump

end
end Ihara.Index
