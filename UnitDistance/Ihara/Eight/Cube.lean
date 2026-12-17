module

public import UnitDistance.Ihara.Eight.Masks

@[expose] public section

/-!
# A cubic initial term in the anchor rows

The two slots for b and b² give a single mask. Its multiples contain
both slots, so their relative weight is t³ divided by (1+t)(1+t²).
-/

namespace UnitDistance.Ihara.Eight
open Three Finset
open UnitDistance.BinaryTower.Bill (weight)
open UnitDistance.BinaryTower.Bill.PBW (order)
open UnitDistance.BinaryTower.DirectGrowth (mon)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
    {F U : Flag K B} {T : Delays.Frame F} {x : Fin 8 → B}
    {a b c d e : B} {t : ℚ} {m : ℕ}

namespace Cube

/-- Removing a required subset gives an arbitrary subset of the remaining slots. -/
theorem required_sum (T : Delays.Frame F) (ht : 0 < t) {A : Finset ℕ} (ha : A ⊆ T.S) :
    (∑ v ∈ T.S.powerset with (∃ u ∈ ({A} : Finset (Finset ℕ)), u ⊆ v), t^T.deg v) =
      (t^T.deg A / (∏ i ∈ A, (1+t^T.w i))) * ∏ i ∈ T.S, (1+t^T.w i) := by
  have hp : (∏ i ∈ A, (1+t^T.w i)) ≠ 0 := (prod_pos fun i _ => by positivity).ne'
  simp only [mem_singleton,exists_eq_left]
  rw [← prod_sdiff ha,mul_left_comm,div_mul_cancel₀ _ hp,mul_comm,prod_one_add,mul_sum]
  symm
  apply sum_bij' (fun w _ => A ∪ w) (fun v _ => v \ A)
  · intro w hw
    exact mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset ha ((mem_powerset.mp hw).trans sdiff_subset)),subset_union_left⟩
  · intro v hv
    refine mem_powerset.mpr fun i hi => ?_
    exact mem_sdiff.mpr ⟨mem_powerset.mp (mem_filter.mp hv).1 (mem_sdiff.mp hi).1,
      (mem_sdiff.mp hi).2⟩
  · intro w hw
    ext i
    have h : i ∈ w → i ∉ A := fun hi => (mem_sdiff.mp (mem_powerset.mp hw hi)).2
    simp only [mem_sdiff,mem_union]
    tauto
  · intro v hv
    have h : A ⊆ v := (mem_filter.mp hv).2
    ext i
    have hi : i ∈ A → i ∈ v := @h i
    simp only [mem_sdiff,mem_union]
    tauto
  · intro w hw
    have hd : Disjoint A w := disjoint_left.mpr fun _ hi hj =>
      (mem_sdiff.mp (mem_powerset.mp hw hj)).2 hi
    rw [prod_pow_eq_pow_sum,← pow_add]
    simp only [Delays.Frame.deg,weight,sum_union hd]

variable [FiniteDimensional K B]

theorem required (hf : Ranks.Filtered F) (hm : F m = ⊥) (ht : 0 < t)
    (T : Delays.Frame F) {A : Finset ℕ} (ha : A ⊆ T.S)
    (hu : Valid F U) (hl : Left F U) (h : T.term A ∈ U (T.deg A)) :
    (t^T.deg A / (∏ i ∈ A, (1+t^T.w i))) * Ranks.hilbert F t m ≤ sz F t m U := by
  have hlead : ∀ u ∈ ({A} : Finset (Finset ℕ)), ∃ z ∈ U (T.deg u), z - T.term u ∈ T.low u := by
    intro u hmem
    rw [mem_singleton] at hmem
    subst u
    exact ⟨_,h,by simp⟩
  have hh := Three.count T {A} ht hf hm hu hl hlead
  rwa [required_sum T ht ha,frame_product T ht hf hm] at hh

theorem from_frame (hf : Ranks.Filtered F) (hm : F m = ⊥) (ht : 0 < t)
    (h : Adapted T a b c d e) :
    t^3/Prices.h t * Ranks.hilbert F t m ≤ sz F t m (ideal F 3 (b^3)) := by
  have hs : ({0,2} : Finset ℕ) ⊆ T.S := by
    simp [insert_subset_iff,h.mem 0 (by decide),h.mem 2 (by decide)]
  have h0 : T.w 0 = 1 := h.weight 0 (by decide)
  have h2 : T.w 2 = 2 := h.weight 2 (by decide)
  have hd : T.deg {0,2} = 3 := by norm_num [Delays.Frame.deg,weight,h0,h2]
  have he : T.term {0,2} = b^3 := by
    rw [Delays.Frame.term,show ({0,2} : Finset ℕ) = {2,0} by decide +kernel,order,
      sort_insert _ (by simp) (by simp),sort_singleton]
    simp only [mon,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      h.fixed 0 (by decide),h.fixed 2 (by decide)]
    exact (pow_succ b 2).symm
  have hb := T.term_mem hf hs
  rw [hd,he] at hb
  have hlead : T.term {0,2} ∈ ideal F 3 (b^3) (T.deg {0,2}) := by
    rw [he,hd]
    exact Masks.generator hf 3 _
  have hh := required hf hm ht T hs (valid_ideal hf hb) (left_ideal hf 3 _) hlead
  have hp : (∏ i ∈ ({0,2} : Finset ℕ), (1+t^T.w i)) = Prices.h t := by
    norm_num [h0,h2,Prices.h]
  rwa [hd,hp] at hh

end Cube

theorem cube_bound [FiniteDimensional K B] (hf : Ranks.Filtered F) (hm : F m = ⊥)
    (ht : 0 < t) (h : ∀ i, ∃ T : Delays.Frame F, Adapted T (seq x i 0) (seq x i 1)
       (seq x i 6) (seq x i 5) (seq x i 4)) (n : ℕ) :
    t^3/Prices.h t * Ranks.hilbert F t m ≤ sz F t m (ideal F 3 ((seq x n 0)^3)) := by
  obtain ⟨_,hh⟩ := Masks.second h n 0
  exact Cube.from_frame hf hm ht hh

end
end UnitDistance.Ihara.Eight
