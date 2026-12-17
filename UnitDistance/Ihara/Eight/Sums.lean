module

public import UnitDistance.Ihara.Eight.Sums.Periods
public import UnitDistance.Ihara.Eight.TypeIndex
public import UnitDistance.Ihara.High.Labels

@[expose] public section

/-!
# Price bound for an arbitrary finite set of equations

The index map is injective on the actual integer pairs. This permits
missing rows at any cutoff and still counts both numerators when a
level contains two admissible equations.
-/

namespace UnitDistance.Ihara.Eight
open Prices Finset
set_option autoImplicit false

theorem Code.price_pos (c : Code) : 0 < Code.price c := by
  unfold Code.price
  apply mul_pos (pow_pos t_pos _)
  split
  · exact cstar_pos
  · exact u_pos _

theorem rowPrice_pos (j m : ℕ) : 0 < rowPrice j m := Code.price_pos _

theorem Sums.tailPrice_pos : 0 < Sums.tailPrice :=
  div_pos periodPrice_pos denominator_pos

/-- Every finite selection leaves a strictly positive tail. -/
theorem code_sum_lt (s : Finset Code) (hs : ∀ c ∈ s, Code.valid c) :
    (∑ c ∈ s, Code.price c) < R := by
  obtain ⟨n,hn⟩ := Sums.contained hs
  refine lt_of_le_of_lt
    (sum_le_sum_of_subset_of_nonneg hn (fun c _ _ => (Code.price_pos c).le)) ?_
  exact (lt_add_of_pos_right _ (mul_pos (pow_pos (pow_pos t_pos 10) n)
    Sums.tailPrice_pos)).trans_eq (Sums.codes_eq n)

variable {L : ℕ}

theorem price_sum_lt (s : Finset (ℕ × ℕ))
    (hs : ∀ u ∈ s, High.label cut L u.1 u.2) :
    (∑ u ∈ s, rowPrice u.1 u.2) < R := by
  let f := fun u : ℕ × ℕ => typeIndex u.1 u.2
  have hi : Set.InjOn f ↑s := by
    intro u hu v hv he
    exact typeIndex_inj (hs u hu) (hs v hv) he
  have hc : ∀ c ∈ s.image f, Code.valid c := by
    intro c hc
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
    exact typeIndex_valid (hs u hu)
  have h := code_sum_lt (s.image f) hc
  rw [sum_image hi] at h
  exact h

theorem price_sum_le (s : Finset (ℕ × ℕ))
    (hs : ∀ u ∈ s, High.label cut L u.1 u.2) :
    (∑ u ∈ s, rowPrice u.1 u.2) ≤ R := (price_sum_lt s hs).le

/-- The existing three-candidate enumeration includes every level at this cut. -/
theorem mem_labels {j m : ℕ} :
    (j,m) ∈ High.labels cut L ↔ High.label cut L j m := by
  rw [High.mem_labels_cutoff]
  refine and_iff_right_of_imp fun h => ?_
  have hg := TypePeriod.growth (High.Profile.entry_of_label h)
  change j < 4 + (L / 1 + 1) * 2
  rw [Nat.div_one]
  rcases h with ⟨h,_⟩ | ⟨_,_,_,_,hw⟩ <;> omega

theorem labels_price_le (L : ℕ) :
    (∑ u ∈ High.labels cut L, rowPrice u.1 u.2) ≤ R :=
  price_sum_le (L:=L) _ (fun _ h => mem_labels.mp h)

/-- This form allows the sum to be indexed by actual row weights. -/
theorem price_sum_le_of_injOn {ι : Type*} (s : Finset ι) (f : ι → ℕ × ℕ)
    (hi : Set.InjOn f ↑s) (hs : ∀ i ∈ s, High.label cut L (f i).1 (f i).2) :
    (∑ i ∈ s, rowPrice (f i).1 (f i).2) ≤ R := by
  have h := price_sum_le (L:=L) (s.image f) (by
    intro u hu
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hu
    exact hs i hi')
  rw [sum_image hi] at h
  exact h

/-- Add any pointwise costs with a common nonnegative normalization. -/
theorem price_weighted_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℕ × ℕ)
    (hi : Set.InjOn f ↑s) (hs : ∀ i ∈ s, High.label cut L (f i).1 (f i).2)
    {b : ℚ} (hb : 0 ≤ b) {v : ι → ℚ}
    (hv : ∀ i ∈ s, v i ≤ rowPrice (f i).1 (f i).2 * b) :
    (∑ i ∈ s, v i) ≤ R * b := by
  refine (sum_le_sum hv).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (price_sum_le_of_injOn s f hi hs) hb

end UnitDistance.Ihara.Eight
