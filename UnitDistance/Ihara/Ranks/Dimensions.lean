module

public import UnitDistance.Ihara.Ranks.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-! Counting new rows after projection to a filtered quotient.
All row-space dimensions use the induced filtration. -/

namespace UnitDistance.Ihara.Ranks
open Module Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000


section Linear

variable {k A V : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup V] [Module k V]

def dim (U : Submodule k V) : ℚ := finrank k U

theorem dim_nonneg (U : Submodule k V) : 0 ≤ dim U := by unfold dim; positivity

variable [FiniteDimensional k A] [FiniteDimensional k V]

theorem dim_mono {U U' : Submodule k V} (h : U ≤ U') : dim U ≤ dim U' :=
  Nat.cast_le.mpr (Submodule.finrank_mono h)

omit [FiniteDimensional k V] in
theorem dim_top : dim (⊤ : Submodule k V) = (finrank k V : ℚ) := by
  rw [dim,finrank_top]

theorem dim_sup (U V' : Submodule k V) :
    dim (U ⊔ V') + dim (U ⊓ V') = dim U + dim V' := by
  simp only [dim,← Nat.cast_add,Submodule.finrank_sup_add_finrank_inf_eq]

omit [FiniteDimensional k V] in
theorem dim_map (f : A →ₗ[k] V) (U : Submodule k A) :
    dim (U.map f) + dim (U ⊓ LinearMap.ker f) = dim U := by
  have he := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at he
  let Z := LinearMap.ker (f.domRestrict U)
  have hi : Z.map U.subtype = U ⊓ LinearMap.ker f := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.property,hw⟩
    · rintro ⟨hu,hf⟩
      exact ⟨⟨_,hu⟩,hf,rfl⟩
  unfold dim
  rw [← hi,← (Z.equivMapOfInjective U.subtype U.subtype_injective).finrank_eq,
    ← Nat.cast_add,show finrank k (U.map f) + finrank k Z = finrank k U from he]

theorem projected (U T : Submodule k V) :
    dim (U.map T.mkQ) = dim (T ⊔ U) - dim T := by
  have h := dim_map T.mkQ U
  rw [Submodule.ker_mkQ,inf_comm] at h
  linarith only [h,dim_sup T U]

theorem new_dim (U : Submodule k V) (Y : Submodule k A) (f : A →ₗ[k] V) :
    dim (U ⊔ Y.map f) - dim U = dim Y - dim (Y ⊓ U.comap f) := by
  rw [← projected,← Submodule.map_comp]
  have h := dim_map (U.mkQ.comp f) Y
  rw [LinearMap.ker_comp,Submodule.ker_mkQ] at h
  exact eq_sub_of_add_eq h

theorem range_dim (U : Submodule k V) (f : A →ₗ[k] V) :
    dim (U ⊔ LinearMap.range f) - dim U = (finrank k A : ℚ) - dim (U.comap f) := by
  simpa only [Submodule.map_top,dim_top,top_inf_eq] using new_dim U ⊤ f

end Linear

variable {k B ι : Type*} [Field k] [Ring B] [Algebra k B]
variable [FiniteDimensional k B] [Fintype ι] {F : ℕ → Submodule k B}

theorem size_eq (F : ℕ → Submodule k B) (n : ℕ) :
    size F n = (finrank k B : ℚ) - dim (F n) := by
  apply eq_sub_of_add_eq
  unfold dim size
  rw [← Nat.cast_add,Submodule.finrank_quotient_add_finrank]

theorem seen_eq (U : Submodule k (ι → B)) (n : ℕ) :
    seen F U n = dim (W F n ⊔ U) - dim (W F n (ι:=ι)) := projected _ _

theorem added_row (U : Submodule k (ι → B)) (r : ι → B) (n : ℕ) :
    seen F (U ⊔ row k r) n - seen F U n =
      (finrank k B : ℚ) - dim ((W F n ⊔ U).comap (multiply k r)) := by
  rw [seen_eq,seen_eq,← sup_assoc,sub_sub_sub_cancel_right,row,range_dim]

theorem seen_row (r : ι → B) (n : ℕ) :
    seen F (row k r) n = (finrank k B : ℚ) - dim ((W F n).comap (multiply k r)) := by
  rw [seen_eq,row,range_dim]

theorem seen_mono {U V : Submodule k (ι → B)} (h : U ≤ V) (n : ℕ) :
    seen F U n ≤ seen F V n :=
  dim_mono (Submodule.map_mono h)

theorem seen_step {S U V : Submodule k (ι → B)} (h : S ≤ U) (n : ℕ) :
    seen F (U ⊔ V) n - seen F U n ≤ seen F (S ⊔ V) n - seen F S n := by
  have hh := dim_mono (inf_le_inf_left V (sup_le_sup_left h (W F n)))
  simp only [seen_eq, ← sup_assoc]
  rw [sup_comm _ V,sup_comm (W F n ⊔ S) V]
  linarith only [hh,dim_sup V (W F n ⊔ U),dim_sup V (W F n ⊔ S)]

end
end UnitDistance.Ihara.Ranks
