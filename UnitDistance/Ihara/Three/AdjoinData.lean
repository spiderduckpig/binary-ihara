module

public import UnitDistance.Ihara.Ranks.Basic

@[expose] public section

/-! # Row spaces and products by the first filtration step

Take the scalar span of the left products so that the definition also
works for a noncommutative coefficient algebra.
-/

namespace UnitDistance.Ihara.Three
open Ranks
noncomputable section
set_option autoImplicit false

variable {K B ι : Type*} [Field K] [Ring B] [Algebra K B]

def firstRows (F : ℕ → Submodule K B) (R : Submodule K (ι → B)) : Submodule K (ι → B) :=
  Submodule.span K {z | ∃ u ∈ F 1, ∃ v ∈ R, z = u • v}

def RowStable (S : Submodule K (ι → B)) : Prop :=
  ∀ u : B, ∀ v ∈ S, u • v ∈ S

variable {F : ℕ → Submodule K B} {R S : Submodule K (ι → B)}

theorem mem_firstRows {u : B} {v : ι → B} (hu : u ∈ F 1) (hv : v ∈ R) :
    u • v ∈ firstRows F R :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

theorem firstRows_le : firstRows F R ≤ S ↔ ∀ u ∈ F 1, ∀ v ∈ R, u • v ∈ S := by
  refine ⟨fun h _ hu _ hv => h (mem_firstRows hu hv), fun h => Submodule.span_le.mpr ?_⟩
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact h u hu v hv

theorem RowStable.sup (hr : RowStable R) (hs : RowStable S) : RowStable (R ⊔ S) := by
  intro u v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  rw [smul_add]
  exact Submodule.add_mem_sup (hr u x hx) (hs u y hy)

theorem RowStable.iSup {J : Sort*} {U : J → Submodule K (ι → B)}
    (h : ∀ j, RowStable (U j)) : RowStable (⨆ j, U j) := by
  intro u v hv
  induction hv using Submodule.iSup_induction' with
  | mem j x hx => exact Submodule.mem_iSup_of_mem j (h j u x hx)
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy

theorem RowStable.row_le (hs : RowStable S) {v : ι → B} (hv : v ∈ S) : row K v ≤ S := by
  rintro _ ⟨u, rfl⟩
  exact hs u v hv

theorem row_stable (K : Type*) [Field K] [Algebra K B] (v : ι → B) : RowStable (row K v) := by
  rintro u _ ⟨a, rfl⟩
  refine ⟨u * a, ?_⟩
  funext j
  exact mul_assoc u a (v j)

theorem rows_stable (K : Type*) [Field K] [Algebra K B] {I : Sort*} (b : I → ι → B) :
    RowStable (⨆ i, row K (b i)) :=
  RowStable.iSup fun i => row_stable K (b i)

end
end UnitDistance.Ihara.Three
