module

public import UnitDistance.Ihara.Eight.Data
public import UnitDistance.Ihara.Three.Count
public import UnitDistance.Ihara.Three.MaskSums

@[expose] public section

/-! # A weighted lower bound for any set of the prescribed singleton masks -/

namespace UnitDistance.Ihara.Eight.Masks
open Three Finset
open UnitDistance.BinaryTower.Bill (weight)
open UnitDistance.BinaryTower.Bill.PBW (order)
open UnitDistance.BinaryTower.DirectGrowth (mon)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
    {F U : Flag K B} {T : Delays.Frame F} {a b c d e : B} {t : ℚ} {m : ℕ}

theorem slot_mem (h : Adapted T a b c d e) (i : ℕ) (hi : i < 22) :
    slot a b c d e i ∈ F (degree i) := by
  rw [← h.fixed i hi, ← h.weight i hi]
  exact T.ladder.member i (h.mem i hi)

theorem selected [FiniteDimensional K B] (hf : Ranks.Filtered F) (hm : F m = ⊥)
    (ht : 0 < t) (h : Adapted T a b c d e) (A : Finset ℕ) (ha : ∀ i ∈ A, i < 22)
    (hu : Valid F U) (hl : Left F U) (hs : ∀ i ∈ A, slot a b c d e i ∈ U (degree i)) :
    (1 - 1 / (∏ i ∈ A, (1 + t^degree i))) * Ranks.hilbert F t m ≤ sz F t m U := by
  let M : Finset (Finset ℕ) := A.image fun i => {i}
  have he : ∀ u ∈ M, ∃ z ∈ U (T.deg u), z - T.term u ∈ T.low u := by
    intro u hmem
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
    refine ⟨slot a b c d e i,?_,?_⟩
    · simpa only [Delays.Frame.deg,weight,sum_singleton,h.weight i (ha i hi)] using hs i hi
    · simp [Delays.Frame.term,mon,order,h.fixed i (ha i hi)]
  have hsub : A ⊆ T.S := fun i hi => h.mem i (ha i hi)
  have hw : (∏ i ∈ A, (1+t^T.w i)) = ∏ i ∈ A, (1+t^degree i) := by
    refine prod_congr rfl fun i hi => ?_
    rw [h.weight i (ha i hi)]
  have hh := Three.count T M ht hf hm hu hl he
  rwa [Three.MaskSums.singleton_sum T ht M hsub rfl, hw, frame_product T ht hf hm] at hh

end
end UnitDistance.Ihara.Eight.Masks
