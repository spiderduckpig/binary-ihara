module

public import UnitDistance.Ihara.Target
public import UnitDistance.Ihara.GenusIndex
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

@[expose] public section

/-!
# Genus and constants from the two affine charts

The existence of just one rational point determines the full constant field.
The dimension of the Čech quotient then follows by a finite lattice index.
No quantitative form of Riemann–Roch is assumed.
-/
namespace UnitDistance.Ihara.Curve
open Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [Algebra F K]

theorem constant_of_eval {s : Set K} (e : normalization s →ₐ[F] F)
    (y : K) (hy : IsAlgebraic F y) : ∃ c : F, algebraMap F K c = y := by
  let A := normalization s
  have hmem : y ∈ A := by
    change y ∈ integralClosure (Algebra.adjoin F s) K
    exact (mem_integralClosure_iff _ _).mpr hy.isIntegral.tower_top
  let z : A := ⟨y,hmem⟩
  have hi : IsIntegral F z :=
    (isIntegral_algHom_iff A.val Subtype.val_injective (x:=z)).mp hy.isIntegral
  have he : z - algebraMap F A (e z) = 0 := by
    by_contra hn
    have hu := ((hi.sub isIntegral_algebraMap).isUnit hn).map e
    simp at hu
  exact ⟨e z,congrArg (fun u : A => (u:K)) (sub_eq_zero.mp he).symm⟩

theorem constant_field {x : K} (p : Points x) :
    ∀ y : K, IsAlgebraic F y → ∃ c : F, algebraMap F K c = y := by
  rcases p with e | e
  · exact constant_of_eval e
  · exact constant_of_eval e.val

abbrev affine (x : K) := (normalization {x}).toSubmodule
abbrev other (x : K) := (normalization {x⁻¹}).toSubmodule
abbrev overlap (x : K) := (normalization {x,x⁻¹}).toSubmodule

theorem constants_dimension {x : K} (p : Points x)
    [FiniteDimensional F ↥(affine x ⊓ other x)] :
    finrank F ↥(affine x ⊓ other x) = 1 := by
  let S := normalization {x} ⊓ normalization {x⁻¹}
  letI : FiniteDimensional F S := ‹FiniteDimensional F ↥(affine x ⊓ other x)›
  change finrank F S = 1
  apply finrank_eq_one (1:S) one_ne_zero
  intro y
  have hi : IsIntegral F y := IsIntegral.of_finite F y
  obtain ⟨c,hc⟩ := constant_field p _ (hi.map S.val).isAlgebraic
  refine ⟨c,Subtype.ext ?_⟩
  change c • (1:K) = (y:K)
  rw [Algebra.smul_def,mul_one]
  exact hc

/-- A larger comparison lattice, typically t^m times the k[t⁻¹]-span
of a k[t]-basis. -/
structure Comparison (x : K) where
  C : Submodule F K
  le : other x ≤ C
  cover : affine x ⊔ C = overlap x
  finite_cut : FiniteDimensional F ↥(affine x ⊓ C)
  finite_index : FiniteDimensional F (C.map (other x).mkQ)

namespace Comparison
variable {x : K} (L : Comparison x)

def cut : ℕ := finrank F ↥(affine x ⊓ L.C)
def index : ℕ := finrank F (L.C.map (other x).mkQ)

theorem genus (p : Points x) :
    FiniteDimensional F (H1 x) ∧ finrank F (H1 x) + L.cut = L.index + 1 := by
  letI := L.finite_cut
  letI := L.finite_index
  letI : FiniteDimensional F ↥(affine x ⊓ other x) :=
    Submodule.finiteDimensional_of_le (inf_le_inf_left _ L.le)
  have h := Index.index_formula (affine x) (other x) L.C L.le
  rw [L.cover,constants_dimension p] at h
  exact h

theorem witness (ht : Transcendental F x)
    (hf : FiniteDimensional (IntermediateField.adjoin F ({x} : Set K)) K)
    (hs : Algebra.IsSeparable (IntermediateField.adjoin F ({x} : Set K)) K)
    {g n : ℕ} (hpos : 0 < n) (pts : Fin n ↪ Points x)
    (he : g + L.cut = L.index + 1) : Witness x g n := by
  let p := pts ⟨0,hpos⟩
  obtain ⟨hfin,hg⟩ := L.genus p
  exact ⟨ht,hf,hs,constant_field p,hfin,Nat.add_right_cancel (hg.trans he.symm),⟨pts⟩⟩

end Comparison
end
end UnitDistance.Ihara.Curve
