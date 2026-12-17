module

public import UnitDistance.Ihara.LineApproximation
public import UnitDistance.Ihara.Lattices

@[expose] public section

/-!
# The initial Euler characteristic

A sum of the individual corrections realizes every tuple of principal
parts on the rational field itself. The other-chart test follows from
the classification of valuations at the poles.
-/
namespace UnitDistance.Ihara.Line
open Seed Curve Triangular Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {K Γ : Type} [Field K] [Algebra k K] [LinearOrderedCommGroupWithZero Γ] {x : K}

def integers (ν : Valuation K Γ) : Submodule k K :=
  (show Place K from { L := K, Γ := Γ, ν := ν, loc := RingHom.id K }).B

theorem integers_iff (ν : Valuation K Γ) (z : K) : z ∈ integers ν ↔ ν z ≤ 1 := Iff.rfl

namespace RationalLine
variable (s : RationalLine x)

def data : Lattices k Face K where
  affine := affine (coord x)
  whole i := integers (s.ν i)

theorem regular (z : K) : s.data.principal z = 0 ↔ ∀ i, s.ν i z ≤ 1 := s.data.kernel z

theorem other_iff {z : K} (hz : z ∈ overlap (coord x)) :
    s.data.principal z = 0 ↔ z ∈ other (coord x) := by
  rw [s.regular]
  constructor
  · intro hr
    apply reciprocal_criterion hz
    intro V hv
    have ht : 1 < V.valuation (coord x) :=
      lt_of_not_ge fun h => hv ((V.valuation_le_one_iff _).mp h)
    obtain ⟨j,hj⟩ := exists_above ht
    obtain ⟨a,b,hb,hc,he⟩ := Residue.reduced_fraction s.transc (s.generates z)
    apply (V.valuation_le_one_iff _).mp
    rw [he,hj.agree s.transc (s.above j) s.transc hb hc,← he]
    exact hr j
  · intro h i
    apply bound_normalization (s.ν i) (s:={(coord x)⁻¹}) _ h
    intro y hy
    rw [Set.mem_singleton_iff.mp hy,map_inv₀]
    exact inv_le_one_of_one_le₀ ((s.above i).large s.transc).le

theorem onto : Function.Surjective (s.data.parts.comp s.data.diagonal) := by
  intro y
  obtain ⟨z,rfl⟩ := s.data.onto y
  choose u hu hi hj using fun i => s.single i (z i)
  let a := ∑ i, u i
  have ha : a ∈ s.data.affine := s.data.affine.sum_mem fun i _ => hu i
  refine ⟨⟨a,ha⟩,?_⟩
  funext i
  change (s.data.whole i).mkQ a = (s.data.whole i).mkQ (z i)
  symm
  apply (Submodule.Quotient.eq _).mpr
  have hm : ∑ j ∈ Finset.univ.erase i, u j ∈ s.data.whole i :=
    (s.data.whole i).sum_mem fun j h => hj j i (Finset.mem_erase.mp h).1.symm
  unfold a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),← sub_sub]
  exact (s.data.whole i).sub_mem (hi i) hm

theorem start (pt : Points (coord x)) : s.data.HasIndex (-1) := by
  obtain ⟨hf,hd⟩ := principal_kernel pt s.data.principal
    (fun _ hy => s.other_iff (affine_le _ hy))
  have ht := LinearMap.range_eq_top.mpr s.onto
  refine ⟨hf,?_,?_⟩
  · unfold Triangular.Q
    rw [ht]
    infer_instance
  · have hz : finrank k (Triangular.Q (s.data.parts.comp s.data.diagonal)) = 0 := by
      unfold Triangular.Q
      rw [ht]
      exact finrank_zero_of_subsingleton
    change finrank k (LinearMap.ker (s.data.parts.comp s.data.diagonal)) = 1 at hd
    rw [hz,hd]
    norm_num

end RationalLine
end
end UnitDistance.Ihara.Line
