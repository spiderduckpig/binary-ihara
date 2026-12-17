module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.ModularLattice

@[expose] public section

/-!
# A two-chart index computation

A and B are the two lattices of regular functions. Enlarge B to C so that
A and C together generate the overlap. Only C/B and A ∩ C have to be finite.
This also works for principal parts with the overlap replaced by a product
of local fields.
-/
namespace UnitDistance.Ihara.Index
open Module LinearMap Submodule
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

theorem rank_map (M : Submodule k V) [FiniteDimensional k M] (f : V →ₗ[k] W) :
    finrank k (M.map f) + finrank k ↥(M ⊓ LinearMap.ker f) = finrank k M := by
  have h := (f.domRestrict M).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← M.finrank_map_subtype_eq,Submodule.map_comap_subtype] at h
  exact h

theorem map_zero_of_le {A B : Submodule k V} (h : A ≤ B) : A.map B.mkQ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨x,hx,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).mpr (h hx)

theorem index_formula (A B C : Submodule k V) (hBC : B ≤ C)
    [FiniteDimensional k ↥(A ⊓ C)] [FiniteDimensional k (C.map B.mkQ)] :
    FiniteDimensional k ((A ⊔ C).map (A ⊔ B).mkQ) ∧
    finrank k ((A ⊔ C).map (A ⊔ B).mkQ) + finrank k ↥(A ⊓ C) =
      finrank k (C.map B.mkQ) + finrank k ↥(A ⊓ B) := by
  have hB : B ≤ LinearMap.ker (A ⊔ B).mkQ := by rw [ker_mkQ]; exact le_sup_right
  let f := B.liftQ (A ⊔ B).mkQ hB
  have hf : f.comp B.mkQ = (A ⊔ B).mkQ := B.liftQ_mkQ _ _
  have hr : (C.map B.mkQ).map f = (A ⊔ C).map (A ⊔ B).mkQ := by
    rw [← Submodule.map_comp,hf,Submodule.map_sup,map_zero_of_le
      (show A ≤ A ⊔ B from le_sup_left),bot_sup_eq]
  have hk : C.map B.mkQ ⊓ LinearMap.ker f = (A ⊓ C).map B.mkQ := by
    rw [map_inf_eq_map_inf_comap,← LinearMap.ker_comp,hf,ker_mkQ,inf_comm,
      sup_comm A B,sup_inf_assoc_of_le A hBC,Submodule.map_sup,map_zero_of_le le_rfl,
      bot_sup_eq]
  have hfirst := rank_map (C.map B.mkQ) f
  rw [hr,hk] at hfirst
  have hsecond := rank_map (A ⊓ C) B.mkQ
  rw [ker_mkQ,inf_assoc,inf_eq_right.mpr hBC] at hsecond
  refine ⟨?_,by omega⟩
  rw [← hr]
  infer_instance

/-- Additivity of the dimension of the escaping principal parts when a
local lattice is tightened. -/
theorem refine_lattice (A B C : Submodule k V) (hBC : B ≤ C)
    [FiniteDimensional k ↥(A ⊓ C)] [FiniteDimensional k (C.map B.mkQ)]
    (hcover : A ⊔ C = ⊤) :
    FiniteDimensional k (V ⧸ (A ⊔ B)) ∧
    finrank k (V ⧸ (A ⊔ B)) + finrank k ↥(A ⊓ C) =
      finrank k (C.map B.mkQ) + finrank k ↥(A ⊓ B) := by
  obtain ⟨hfin,h⟩ := index_formula A B C hBC
  rw [hcover,Submodule.map_top,Submodule.range_mkQ] at hfin h
  refine ⟨?_,?_⟩
  · exact Module.Finite.of_surjective (Submodule.subtype ⊤)
      (fun y => ⟨⟨y,Submodule.mem_top⟩,rfl⟩)
  · rw [finrank_top] at h
    exact h

end
end UnitDistance.Ihara.Index
