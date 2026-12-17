module

public import UnitDistance.Ihara.Three.MaskData
public import UnitDistance.Ihara.Three.LadderPrices.Basic
public import UnitDistance.Ihara.Three.Symbols.Interface

@[expose] public section

/-!
# Exact weighted counts of the three families of PBW masks

The subsets missing all distinguished singleton slots form the
powerset of the remaining slots. Their total weight is the product
over the frame divided by the factors for the distinguished slots.
-/

namespace UnitDistance.Ihara.Three.MaskSums
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {k B : Type} [Field k] [Ring B] [Algebra k B]
    {F : ℕ → Submodule k B} (T : Delays.Frame F) {t : ℚ}

private def avoids (A v : Finset ℕ) : Prop := ∀ i ∈ A, i ∉ v

private theorem total (t : ℚ) (S : Finset ℕ) :
    (∑ v ∈ S.powerset, t^T.deg v) = ∏ i ∈ S, (1+t^T.w i) := by
  simp only [prod_one_add,prod_pow_eq_pow_sum,Delays.Frame.deg,BinaryTower.Bill.weight]

private theorem avoid_sum (ht : 0 < t) {A : Finset ℕ} (ha : A ⊆ T.S) :
    (∑ v ∈ T.S.powerset with avoids A v, t^T.deg v) =
      (1 / ∏ i ∈ A, (1+t^T.w i)) * ∏ i ∈ T.S, (1+t^T.w i) := by
  have he : T.S.powerset.filter (avoids A) = (T.S \ A).powerset := by
    ext v
    simp only [mem_filter,mem_powerset]
    constructor
    · rintro ⟨hv,h⟩ i hi
      exact mem_sdiff.mpr ⟨hv hi,fun h' => h i h' hi⟩
    · intro h
      exact ⟨fun _ hi => (mem_sdiff.mp (h hi)).1,fun i hi hv => (mem_sdiff.mp (h hv)).2 hi⟩
  have hp : (∏ i ∈ A, (1+t^T.w i)) ≠ 0 := (prod_pos (fun i _ => by positivity)).ne'
  rw [he,total,← prod_sdiff ha,one_div,mul_left_comm,inv_mul_cancel₀ hp,mul_one]

theorem singleton_sum (ht : 0 < t) (M : Finset (Finset ℕ))
    {A : Finset ℕ} (ha : A ⊆ T.S) (hm : M = A.image fun i => {i}) :
    (∑ v ∈ T.S.powerset with (∃ u ∈ M, u ⊆ v), t^T.deg v) =
      (1 - 1 / (∏ i ∈ A, (1+t^T.w i))) * ∏ i ∈ T.S, (1+t^T.w i) := by
  rw [sub_mul,one_mul,← avoid_sum T ht ha,← total]
  simp only [sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  have hit : (∃ u ∈ M, u ⊆ v) ↔ ¬avoids A v := by
    simp [hm,avoids]
  by_cases h : avoids A v <;> simp [hit,h]

private theorem fixed_product (hw : ∀ i < 12, T.w i = Symbols.degree i)
    (t : ℚ) {A : Finset ℕ} (ha : A ⊆ range 12) :
    (∏ i ∈ A, (1+t^T.w i)) = ∏ i ∈ A, (1+t^Symbols.degree i) := by
  refine prod_congr rfl (fun i hi => ?_)
  rw [hw i (mem_range.mp (ha hi))]

variable (ht : 0 < t) (hs : range 12 ⊆ T.S)
    (hw : ∀ i < 12, T.w i = Symbols.degree i)
include ht hs hw

/-- The first two distinguished powers contribute the fraction α. -/
theorem single_sum :
    (∑ v ∈ T.S.powerset with (∃ u ∈ singleMasks, u ⊆ v), t^T.deg v) =
      LadderPrices.α t * ∏ i ∈ T.S, (1 + t^T.w i) := by
  have ha : ({0,3} : Finset ℕ) ⊆ range 12 := by decide +kernel
  rw [singleton_sum T ht singleMasks (ha.trans hs) (by decide +kernel),fixed_product T hw t ha]
  norm_num [prod_insert,Symbols.degree,LadderPrices.α,LadderPrices.h]

/-- Five singleton masks account for a fraction 1 − β. -/
theorem pair_sum :
    (∑ v ∈ T.S.powerset with (∃ u ∈ pairMasks, u ⊆ v), t^T.deg v) =
      (1 - LadderPrices.β t) * ∏ i ∈ T.S, (1 + t^T.w i) := by
  have ha : ({1,4,3,11,9} : Finset ℕ) ⊆ range 12 := by decide +kernel
  rw [singleton_sum T ht pairMasks (ha.trans hs) (by decide +kernel),fixed_product T hw t ha]
  congr 1
  norm_num [prod_insert,Symbols.degree,LadderPrices.β,LadderPrices.H,LadderPrices.h]
  ring

/-- The slots for Z and its bracket with c add factors of degrees 3 and 4. -/
theorem extended_sum :
    (∑ v ∈ T.S.powerset with (∃ u ∈ extendedMasks, u ⊆ v), t^T.deg v) =
      (1 - LadderPrices.γ t) * ∏ i ∈ T.S, (1 + t^T.w i) := by
  have ha : ({2,5,4,6,7,11,10} : Finset ℕ) ⊆ range 12 := by decide +kernel
  rw [singleton_sum T ht extendedMasks (ha.trans hs) (by decide +kernel),fixed_product T hw t ha]
  congr 1
  norm_num [prod_insert,Symbols.degree,LadderPrices.γ,LadderPrices.D,LadderPrices.H,LadderPrices.h]
  ring

end
end UnitDistance.Ihara.Three.MaskSums
