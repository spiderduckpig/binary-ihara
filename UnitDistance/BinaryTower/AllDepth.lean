module

public import UnitDistance.BinaryTower.BoundedField
public import UnitDistance.BinaryTower.CoordinateDepth

@[expose] public section

/-! Every element of the generated Galois field has Taylor coefficients
bounded below at exactly the requested rational weight. -/
namespace UnitDistance.BinaryTower.Slope.Hasse
open PowerSeries Finset Coordinates Coordinates.Place Depth
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

variable {B E : Type} [Field B] [Field E] [Algebra (Laurent B) E]
    [CharP B 2] [CharP E 2] [FiniteDimensional (Laurent B) E]
    {A : Cut} {D : Depth E} {e : ℤ} (d : BaseDepth B D (e*A.b))
    (T : Expansion B E) {R : Type} [Ring R] [CharP R 2] [Finite R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L N : ℕ}

include d in
theorem all_depth [Fintype B] (hB : Fintype.card B = 64)
    (he : 0 ≤ e) (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (h₀ : W 0 = ⊤) (hn : W (L+1) = ⊥) (g : Weights W x) (h : Anchors A x L)
    (hgen : Generated (Laurent B) E (pole B x N) (s B) N) (z : E) :
    D.Bounded (e*A.a) (T.op z) := by
  have hr := mul_nonneg he (Nat.cast_nonneg (α:=ℤ) A.a)
  let S := boundedField d T hr
  have hc {n : ℕ} (hn : 0 < n) (a : E) (ha : a^(2^n) = a) : a ∈ S := by
    rw [show S = boundedField d T hr from rfl,bounded_iff,T.constants hn ha]
    exact D.bounded_C _ _
  have hh : S = ⊤ := by
    apply hgen S (hc hN)
    intro w ht
    apply adjoin_images (F:=rational B) w S
    · rintro _ ⟨⟨j,f⟩,rfl⟩
      exact coordinate_depth d T he hN hx h₀ hn g h w ht j.val f
    let v := w.comp (algebraMap (rational B) (ground B x N))
    change ∀ y, v y ∈ S
    apply adjoin_images (F:=B) v S
    · rintro _ (rfl : _ = s B)
      have hv : w (pole B x N) ∈ S := by
        rw [← inv_eq_of_mul_eq_one_right ht]
        exact S.inv_mem (S.algebraMap_mem _)
      have hp (hs : s B ∈ rational B) : v ⟨s B,hs⟩ = w (pole B x N) := by
        apply congrArg w
        exact Subtype.ext (coeffs_X B).symm
      exact (congrArg (fun y : E => y ∈ S) (hp (IntermediateField.subset_adjoin B {s B}
        (Set.mem_singleton (s B))))).mpr hv
    · intro b
      suffices v (algebraMap B (rational B) b) ^ (2^6:ℕ) = v (algebraMap B (rational B) b) from
        hc (n:=6) (by decide) _ this
      rw [← map_pow,← map_pow,show (2:ℕ)^6 = Fintype.card B by rw [hB]; decide,FiniteField.pow_card]
  exact (bounded_iff d T hr z).mp (show z ∈ S by rw [hh]; exact IntermediateField.mem_top)

end
end UnitDistance.BinaryTower.Slope.Hasse
