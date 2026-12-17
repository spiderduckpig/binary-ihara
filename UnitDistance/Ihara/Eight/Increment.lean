module

public import UnitDistance.Ihara.Eight.Increment.Mass

@[expose] public section

/-!
# Cost increase from a row modulo its predecessors

A layer lost for q cutoffs earns a finite geometric discount. Layers
lost permanently receive a further discount for every remaining cutoff.
The exact formula uses a finite terminal weight.
-/

namespace UnitDistance.Ihara.Eight
open _root_.Ihara Three Ranks Finset Increment
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K B ι : Type} [Field K] [Ring B] [Algebra K B]
    {F : Flag K B} {R : Submodule K (ι → B)} {b : ι → B} {d L : ℕ} {t : ℚ}
    [FiniteDimensional K B] [FiniteDimensional K R]

/-- Charge the first Q delays individually, then keep only the classes
which can be lifted to multipliers sending the entire row into R. -/
theorem inc_tail (hf : Filtered F) (hm : F L = ⊥) (ht : 0 < t) (ht' : t < 1)
    (hr : RowStable R) (hd : 0 < d) (hb : b ∈ R ⊔ Ranks.W F (d-1)) (Q : ℕ) :
    inc F R b t L ≤ t^d * (hilbert F t L - (1-t) *
      (∑ q ∈ range Q, t^q * sz F t L (Delay F R b d (q+1))) -
      t^Q * sz F t L (Delay F R b d L)) := by
  rw [← mass_estimate hf hm ht R b d Q le_rfl,← mass_gain hf hm R b t (show L ≤ d+L+Q by omega)]
  apply mass_mono ht ht'
  intro n
  rw [gain_sum hf hm,← Fin.sum_univ_eq_sum_range]
  exact sum_le_sum fun s _ => (compare_step hf hm hr hd hb Q s n).1

/-- The finite expression is exact if every delay omitted from the sum
already requires an exact relation. -/
theorem inc_eq_of_le (hf : Filtered F) (hm : F L = ⊥) (ht : 0 < t)
    (hr : RowStable R) (hd : 0 < d) (hb : b ∈ R ⊔ Ranks.W F (d-1))
    {Q : ℕ} (hQ : L ≤ d+Q) :
    inc F R b t L = t^d * (hilbert F t L - (1-t) *
      (∑ q ∈ range Q, t^q * sz F t L (Delay F R b d (q+1))) -
      t^Q * sz F t L (Delay F R b d L)) := by
  rw [← mass_estimate hf hm ht R b d Q le_rfl,← mass_gain hf hm R b t (show L ≤ d+L+Q by omega)]
  apply congrArg (mass t (d+L+Q))
  funext n
  rw [gain_sum hf hm,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun s _ => (compare_step hf hm hr hd hb Q s n).2 hQ

theorem inc_eq (hf : Filtered F) (hm : F L = ⊥) (ht : 0 < t)
    (hr : RowStable R) (hd : 0 < d) (hb : b ∈ R ⊔ Ranks.W F (d-1)) :
    inc F R b t L = t^d * (hilbert F t L - (1-t) *
      (∑ q ∈ range L, t^q * sz F t L (Delay F R b d (q+1))) -
      t^L * sz F t L (Delay F R b d L)) :=
  inc_eq_of_le hf hm ht hr hd hb (Nat.le_add_left L d)

theorem inc_le (hf : Filtered F) (hm : F L = ⊥) (ht : 0 < t) (ht' : t < 1)
    (hr : RowStable R) (hd : 0 < d) (hb : b ∈ R ⊔ Ranks.W F (d-1)) (Q : ℕ) :
    inc F R b t L ≤ t^d * (hilbert F t L - (1-t) *
      ∑ q ∈ range Q, t^q * sz F t L (Delay F R b d (q+1))) := by
  refine (inc_tail hf hm ht ht' hr hd hb Q).trans ?_
  exact mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg (pow_nonneg ht.le _) (sz_nonneg ht.le (delay_valid hf))))
    (pow_nonneg ht.le _)

theorem inc_one (hf : Filtered F) (hm : F L = ⊥) (ht : 0 < t) (ht' : t < 1)
    (hr : RowStable R) (hd : 0 < d) (hb : b ∈ R ⊔ Ranks.W F (d-1)) :
    inc F R b t L ≤ t^d * (hilbert F t L - (1-t) * sz F t L (Delay F R b d 1)) := by
  simpa using inc_le hf hm ht ht' hr hd hb 1

theorem inc_permanent (hf : Filtered F) (hm : F L = ⊥) (ht : 0 < t) (ht' : t < 1)
    (hr : RowStable R) (hd : 0 < d) (hb : b ∈ R ⊔ Ranks.W F (d-1)) :
    inc F R b t L ≤ t^d * (hilbert F t L - sz F t L (Delay F R b d L)) := by
  simpa using inc_tail hf hm ht ht' hr hd hb 0

end
end UnitDistance.Ihara.Eight
