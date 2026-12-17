module

public import UnitDistance.Ihara.Fox.Coordinates
public import UnitDistance.Ihara.Ranks.Dimensions

@[expose] public section

/-!
# Dimension of derivations of a base-changed presentation

The coordinates of a derivation form precisely the annihilator of the
sum of the filtration subspace and all left multiples of relation rows.
This gives equality at each cutoff, without a finiteness hypothesis on
the presentation or injectivity of the representation.
-/

namespace UnitDistance.Ihara.Fox
open UnitDistance.BinaryTower.Presentation Ranks Module
open scoped Classical TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {k B ι : Type} [Field k] [Algebra (ZMod 2) k] [Ring B]
  [Algebra k B] [Algebra (ZMod 2) B] [Fintype ι] [FiniteDimensional k B]

omit [Algebra (ZMod 2) k] [Algebra (ZMod 2) B] in
theorem coordinates_finrank (ι : Type) [Fintype ι] (F : ℕ → Submodule k B) (n : ℕ) :
    Fintype.card ι * finrank k (B ⧸ F n) + finrank k (W F n (ι:=ι)) =
      finrank k (ι → B) := by
  have h := ((F n).mkQ.compLeft ι).finrank_range_add_finrank_ker
  rw [LinearMap.ker_compLeft,Submodule.ker_mkQ,LinearMap.range_compLeft,
    Submodule.range_mkQ,Submodule.pi_top,finrank_top,Module.finrank_pi_fintype] at h
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  exact h

variable (R : Set (Free ι))
  (ε : (k ⊗[ZMod 2] AlgebraOf R) →ₐ[k] k)
  (φ : (k ⊗[ZMod 2] AlgebraOf R) →ₐ[k] B)
  (F : ℕ → Submodule k B) (hF : Filtered F)
  (hε : ∀ i, ε ((1 : k) ⊗ₜ[ZMod 2] gen R i) = 0)
  (x : ι → B) (hx : ∀ i, φ ((1 : k) ⊗ₜ[ZMod 2] gen R i) = x i)
  (n : ℕ)

include hF hε hx in
theorem finrank_Der :
    finrank k (Der ε φ F n) + finrank k (kernelRows R x F n) = finrank k (ι → B) := by
  have e := LinearEquiv.ofInjective (read R ε φ F n) (read_injective R ε φ F hε x hx n)
  rw [e.finrank_eq,range_read R ε φ F hF hε x hx n,add_comm]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

include hF hε hx in
/-- A generator contributes the dual of `B ⧸ F n`. The exact loss is the
dimension of the relation rows after projecting each column to this quotient. -/
theorem rank_eq :
    (finrank k (Der ε φ F n) : ℚ) + seen F (⨆ p ∈ R, row k (D x p)) n =
      (Fintype.card ι : ℚ) * size F n := by
  rw [seen_eq,size,← add_sub_assoc,sub_eq_iff_eq_add]
  unfold Ranks.dim
  rw [← Nat.cast_add,← Nat.cast_mul,← Nat.cast_add]
  exact congrArg (fun m : ℕ => (m : ℚ))
    ((finrank_Der R ε φ F hF hε x hx n).trans (coordinates_finrank ι F n).symm)

end
end UnitDistance.Ihara.Fox
