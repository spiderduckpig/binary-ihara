module

public import UnitDistance.Ihara.Ranks.Dimensions
public import UnitDistance.BinaryTower.Filtered

@[expose] public section

/-!
# A triangular spanning family with the terminal weight retained

A column of degree d can first be seen at cutoff d. The cutoff average
of its visibility is exactly t^d once d is reached. A PBW basis in the
coefficient ring uses the same convention with a shift of one.
-/

namespace UnitDistance.Ihara.Delays
open _root_.Ihara Finset Module
open UnitDistance.BinaryTower.Filtered (Raises visible)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {k B ι I : Type} [Field k] [Ring B] [Algebra k B]
    {F : ℕ → Submodule k B} {m : ℕ} {t : ℚ}

theorem mass_gate (t : ℚ) (d m : ℕ) :
    mass t m (fun n => if d ≤ n then (1:ℚ) else 0) =
      if d ≤ m then t^d else 0 := by
  rw [mass, BinaryTower.Filtered.delay_sum]
  split <;> ring

def shifted (F : ℕ → Submodule k B) (n : ℕ) : Submodule k (ι → B) :=
  Ranks.W F (n-1)

theorem anti_shifted (hf : Ranks.Filtered F) : Antitone (shifted (ι:=ι) F) := by
  intro i j hij r hr
  exact Ranks.mem_W.mpr fun z => hf.anti (Nat.sub_le_sub_right hij 1) (Ranks.mem_W.mp hr z)

theorem cost_le [Fintype I] [Fintype ι] [FiniteDimensional k B]
    {U : Submodule k (ι → B)} {b : I → ι → B}
    {before : I → I → Prop} {d : I → ℕ}
    (hf : Ranks.Filtered F) (ht : 0 < t) (ht' : t < 1)
    (hspan : U ≤ Submodule.span k (Set.range b))
    (hwf : WellFounded before) (h : Raises (shifted F) b before d) (m : ℕ) :
    Ranks.cost F U t m ≤ ∑ i, t^(d i) := by
  have hbound (n : ℕ) : Ranks.seen F U n ≤ ∑ i, if d i ≤ n then (1:ℚ) else 0 := by
    apply (Ranks.seen_mono hspan n).trans
    have he : Ranks.seen F (Submodule.span k (Set.range b)) n =
        (visible (shifted F) b n : ℚ) := by
      rw [Ranks.seen, Submodule.map_span, ← Set.range_comp]
      rfl
    rw [he]
    exact h.visible_le (anti_shifted hf) hwf n
  apply (mass_mono ht ht' m hbound).trans
  rw [mass_sum t m univ (fun i n => if d i ≤ n then (1:ℚ) else 0)]
  refine sum_le_sum fun i _ => ?_
  rw [mass_gate]
  split
  · exact le_rfl
  exact pow_nonneg ht.le _

theorem hilbert_nonneg (F : ℕ → Submodule k B) (ht : 0 < t) (ht' : t < 1) (m : ℕ) :
    0 ≤ Ranks.hilbert F t m := by
  have hh := mass_mono (a:=fun _ => 0) (b:=Ranks.size F) ht ht' m
    (fun n => by unfold Ranks.size; positivity)
  simp only [mass, mul_zero, sum_const_zero, add_zero] at hh
  exact div_nonneg hh ht.le

/-- If filtered generators of a prescribed cardinality span each layer,
their weighted count is a lower bound on the Hilbert mass. This direction
uses only the count at the terminal level and spanning above each cutoff. -/
theorem weighted_count [Fintype I] [FiniteDimensional k B]
    (ht : 0 < t) (ht' : t < 1) (hf : Ranks.Filtered F) (hm : F m = ⊥)
    (a : I → ℕ) (x : I → B) (hc : Fintype.card I = finrank k B)
    (h : ∀ n, F n ≤ Submodule.span k (Set.range (fun i : {i // n ≤ a i} => x i.val))) :
    (∑ i, t^(a i)) ≤ Ranks.hilbert F t m := by
  let d (i : I) := min (a i + 1) m
  have hbound (n : ℕ) : (∑ i, if d i ≤ n then (1:ℚ) else 0) ≤ Ranks.size F n := by
    rw [Ranks.size_eq]
    by_cases hn : m ≤ n
    · have hz : F n = ⊥ := by
        exact le_bot_iff.mp ((hf.anti hn).trans hm.le)
      rw [hz, Ranks.dim, finrank_bot, Nat.cast_zero, sub_zero, ← hc]
      exact (sum_le_sum (g:=fun _ => (1:ℚ)) (fun i _ => by split <;> simp)).trans
        (by simp)
    · have hh : finrank k (F n) ≤ Fintype.card {i // n ≤ a i} :=
        (Submodule.finrank_mono (h n)).trans (finrank_range_le_card _)
      have he : Fintype.card {i // n ≤ a i} + Fintype.card {i // ¬ n ≤ a i} =
          Fintype.card I := by
        rw [Fintype.card_subtype_compl]
        exact Nat.add_sub_of_le (Fintype.card_subtype_le _)
      have he' : (∑ i, if d i ≤ n then (1:ℚ) else 0) =
          (Fintype.card {i // ¬ n ≤ a i} : ℚ) := by
        simp only [d, min_le_iff, hn, or_false, Nat.add_one_le_iff, not_le]
        simp [Fintype.card_subtype]
      rw [he', Ranks.dim, ← hc, le_sub_iff_add_le]
      exact_mod_cast (show Fintype.card {i // ¬ n ≤ a i} + finrank k (F n) ≤
        Fintype.card I by omega)
  have hh := mass_mono ht ht' m hbound
  rw [mass_sum t m univ (fun i n => if d i ≤ n then (1:ℚ) else 0)] at hh
  rw [Ranks.hilbert, le_div_iff₀ ht, sum_mul]
  apply le_trans _ hh
  refine sum_le_sum fun i _ => ?_
  rw [mass_gate, ite_eq_left (show d i ≤ m from min_le_right _ _), ← pow_succ]
  exact pow_le_pow_of_le_one ht.le ht'.le (min_le_left _ _)

end
end UnitDistance.Ihara.Delays
