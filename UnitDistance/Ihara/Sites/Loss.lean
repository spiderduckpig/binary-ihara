module

public import UnitDistance.Ihara.Sites.Basic

@[expose] public section

/-!
# The scalar restriction index on the chart

The absolute local data use the image of the power series ring as their
regular subspace. The frame uses the valuation subring. Identifying these
lattices identifies the two principal-part maps, including their cokernels.
-/

namespace UnitDistance.Ihara.Sites
open _root_.Ihara LaurentSeries Curve Six Module Triangular
open scoped Series
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2300

variable {S : Type} {f : S → ℕ} {n g₀ : ℕ} (s : SeedData S f n g₀) (M : ∀ i, Model (s.R i))

local instance charO : CharP (O s) 2 :=
  charP_of_injective_ringHom (algebraMap (ZMod 2) (O s)).injective 2

attribute [local instance high] scalar

abbrev Parts := ∀ i, (data s M i).F ⧸ (data s M i).regular.U

def partEquiv : Place.Space s.P ≃ₗ[F] Parts s M :=
  LinearEquiv.piCongrRight fun i =>
    Submodule.quotEquivOfEq (s.P i).B (data s M i).regular.U
      (Submodule.ext fun x => (regular s M i x).symm)

theorem partEquiv_apply (x : affine s.t) :
    partEquiv s M (Place.read s.P x) = PlaceData.principal (O s) (data s M) x := rfl

theorem cokernelEquiv :
    Nonempty ((Place.Space s.P ⧸ (affine s.t).map (Place.read s.P)) ≃ₗ[F]
      PlaceData.Cokernel (O s) (data s M)) := by
  have h := transport ((Place.read s.P).domRestrict (affine s.t))
    (PlaceData.principal (O s) (data s M)) LinearMap.id Function.surjective_id
    (partEquiv s M) (partEquiv_apply s M)
  unfold Q at h
  rw [LinearMap.range_domRestrict] at h
  exact h

theorem cokernel :
    FiniteDimensional F (PlaceData.Cokernel (O s) (data s M)) ∧
      finrank F (PlaceData.Cokernel (O s) (data s M)) = g₀+1 := by
  obtain ⟨e⟩ := cokernelEquiv s M
  let := s.index.1
  exact ⟨FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective,
    e.finrank_eq.symm.trans (by exact_mod_cast s.index.2)⟩

theorem loss [Fintype s.I] {c : ℕ} (h : Fintype.card s.I ≤ c+1) :
    Loss c (resScalar (ZMod 2) (places s M).r (places s M).continuous) := by
  let := fraction s
  let := closed s
  let := (cokernel s M).1
  exact PlaceData.loss (O s) (data s M) (detects s M) h

end
end UnitDistance.Ihara.Sites
