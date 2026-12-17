module

public import UnitDistance.Ihara.Induction.Bounds

@[expose] public section

/-!
# Normalized cost of extending a relation submodule

The weighted rank comparison uses a cutoff of twice m for the two
convolutions. Both individual filtrations terminate at m. The dimensions
of successive layers have no shift, while seen and cost already account
for the degree-one shift of each column.
-/

namespace UnitDistance.Ihara.Induction
open GroupAugmentation Ranks Module Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

open _root_.Ihara (mass mass_step mass_mono mass_convolution Stable)
variable {k B C P ι : Type} [Field k] [Ring B] [Algebra k B] [Ring C] [Algebra k C]
  [Group P] {F : ℕ → Submodule k B} {G : ℕ → Submodule k C} {m : ℕ} {t : ℚ}

theorem power_filtered (k P : Type) [Field k] [Group P] : Filtered (power k P) where
  anti := power_antitone k P
  whole := power_zero k P
  mul := fun hx hy => mul_mem_add k P hx hy

theorem seen_stable (hF : Filtered F) (hB : F m = ⊥) (L : Submodule k (ι → B)) :
    Stable (seen F L) m := by
  have h (n : ℕ) (hn : m ≤ n) : F n = ⊥ := bot_unique ((hF.anti hn).trans hB.le)
  intro n hn
  unfold seen W
  rw [h n hn,h (n+1) (by omega)]

theorem hilbert_nonneg (F : ℕ → Submodule k B) (ht : 0 < t) (ht' : t ≤ 1) (m : ℕ) :
    0 ≤ hilbert F t m := by
  have h : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  unfold hilbert mass Ranks.size
  positivity

variable [FiniteDimensional k B]

theorem hilbert_pos [Nontrivial B] (hB : F m = ⊥) (ht : 0 < t) (ht' : t ≤ 1) :
    0 < hilbert F t m := by
  have hs : 0 < Ranks.size F m := by
    rw [size_eq,hB,dim,finrank_bot,Nat.cast_zero,sub_zero]
    exact Nat.cast_pos.mpr (finrank_pos (R:=k) (M:=B))
  have hn : 0 ≤ ∑ n ∈ range m, t^n * Ranks.size F n := by
    refine sum_nonneg fun n _ => mul_nonneg (pow_nonneg ht.le _) ?_
    exact Nat.cast_nonneg _
  unfold hilbert mass
  exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hn)
    (mul_pos (pow_pos ht m) hs)) ht

theorem layer_eq (hF : Filtered F) (i : ℕ) :
    Ranks.size F (i+1) - Ranks.size F i = (layer F i : ℚ) := by
  have h := dim_map (F (i+1)).mkQ (F i)
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (hF.anti (Nat.le_succ i))] at h
  rw [size_eq,size_eq]
  change _ = dim ((F i).map (F (i+1)).mkQ)
  linarith only [h]

theorem hilbert_sum (hF : Filtered F) (ht : 0 < t) (m : ℕ) :
    hilbert F t m = ∑ i ∈ range m, (layer F i : ℚ) * t^i := by
  unfold hilbert
  apply (div_eq_iff ht.ne').mpr
  induction m with
  | zero => simp [mass,size_eq,hF.whole,dim_top]
  | succ m ih =>
    rw [mass_step,ih,layer_eq hF,sum_range_succ,pow_succ]
    ring

variable [Finite ι]

theorem seen_zero (hF : Filtered F) (L : Submodule k (ι → B)) : seen F L 0 = 0 := by
  let := Fintype.ofFinite ι
  have hz : W F 0 (ι:=ι) = ⊤ := by ext; simp [mem_W,hF.whole]
  rw [seen_eq,hz,top_sup_eq,sub_self]

theorem convolve [FiniteDimensional k C] (hF : Filtered F) (hG : Filtered G)
    (hC : G m = ⊥) (ht : 0 < t) (L : Submodule k (ι → C)) :
    mass t (m+m) (fun n => ∑ i ∈ range m, (layer F i : ℚ) * seen G L (n-i)) =
      cost G L t m * hilbert F t m := by
  rw [mass_convolution t m (seen G L) (seen_zero hG L) (seen_stable hG hC L)
    (fun i => (layer F i : ℚ)),hilbert_sum hF ht,mul_comm]
  rfl

variable [Finite P]

/-- The normalized cost cannot increase under a filtered algebra map.
The column type only needs to be finite, and the target may be noncommutative. -/
theorem normalized (ρ : A k P →ₐ[k] B)
    (hF : Filtered F) (hρ : ∀ n, ∀ a ∈ power k P n, ρ a ∈ F n)
    (hH : power k P m = ⊥) (hB : F m = ⊥) (ht : 0 < t) (ht' : t ≤ 1)
    {L : Submodule k (ι → A k P)} (hl : LeftStable L) :
    cost F (extended ρ L) t m * hilbert (power k P) t m ≤
      cost (power k P) L t m * hilbert F t m := by
  have hp := power_filtered k P
  rw [← convolve hp hF hB ht,← convolve hF hp hH ht]
  have h (n : ℕ) :
      (∑ i ∈ range m, (layer (power k P) i : ℚ) * seen F (extended ρ L) (n-i)) ≤
      ∑ i ∈ range m, (layer F i : ℚ) * seen (power k P) L (n-i) := by
    unfold seen
    exact_mod_cast (lower ρ F hl n m).trans (upper ρ L hF hρ n m hB)
  rcases ht'.lt_or_eq with ht'|rfl
  · exact mass_mono ht ht' _ h
  · simpa [mass] using h (m+m)

/-- The quotient form for nonzero B. The cross-multiplied result above
also works if B is zero. -/
theorem normalized_div [Nontrivial B] (ρ : A k P →ₐ[k] B)
    (hF : Filtered F) (hρ : ∀ n, ∀ a ∈ power k P n, ρ a ∈ F n)
    (hH : power k P m = ⊥) (hB : F m = ⊥) (ht : 0 < t) (ht' : t ≤ 1)
    {L : Submodule k (ι → A k P)} (hl : LeftStable L) :
    cost F (extended ρ L) t m / hilbert F t m ≤
      cost (power k P) L t m / hilbert (power k P) t m :=
  (div_le_div_iff₀ (hilbert_pos hB ht ht') (hilbert_pos hH ht ht')).mpr
    (normalized ρ hF hρ hH hB ht ht' hl)

variable {J : Type*}

/-- A row family can have an arbitrary index type, even if it is infinite. -/
theorem cost_rows_le (ρ : A k P →ₐ[k] B)
    (hF : Filtered F) (hρ : ∀ n, ∀ a ∈ power k P n, ρ a ∈ F n)
    (hH : power k P m = ⊥) (hB : F m = ⊥) (ht : 0 < t) (ht' : t ≤ 1)
    (r : J → ι → A k P) :
    cost F (⨆ j, row k (ρ ∘ r j)) t m * hilbert (power k P) t m ≤
    cost (power k P) (⨆ j, row k (r j)) t m * hilbert F t m := by
  rw [← extended_rows ρ r]
  exact normalized ρ hF hρ hH hB ht ht' (rows_stable r)

/-- A local rational bound transfers with the same constant c. -/
theorem transfer (ρ : A k P →ₐ[k] B)
    (hF : Filtered F) (hρ : ∀ n, ∀ a ∈ power k P n, ρ a ∈ F n)
    (hH : power k P m = ⊥) (hB : F m = ⊥) (ht : 0 < t) (ht' : t ≤ 1)
    (r : J → ι → A k P) {c : ℚ}
    (hc : cost (power k P) (⨆ j, row k (r j)) t m ≤ c * hilbert (power k P) t m) :
    cost F (⨆ j, row k (ρ ∘ r j)) t m ≤ c * hilbert F t m := by
  apply le_of_mul_le_mul_right _ (hilbert_pos hH ht ht')
  exact (cost_rows_le ρ hF hρ hH hB ht ht' r).trans
    ((mul_le_mul_of_nonneg_right hc (hilbert_nonneg F ht ht' m)).trans_eq (by ring))

end
end UnitDistance.Ihara.Induction
