module

public import UnitDistance.Ihara.Three.Visibility.Estimate

@[expose] public section

/-!
# Summing the row bounds

All layers stop changing after their finite windows. The actual visibility
has already stabilized at m, so the average can be taken at one common
cutoff beyond every window, including those starting after m.
-/

namespace UnitDistance.Ihara.Three.Visibility
open _root_.Ihara Ranks Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem interchange (t : ℚ) (d m Q : ℕ) (x : ℕ → ℚ) (u : ℕ → ℕ → ℚ) :
    (∑ s ∈ range m, t^(d+s) * (x s - (1-t) * ∑ q ∈ range Q, t^q * u q s)) =
      t^d * ((∑ s ∈ range m, t^s * x s) -
        (1-t) * ∑ q ∈ range Q, t^q * ∑ s ∈ range m, t^s * u q s) := by
  calc
    _ = ∑ s ∈ range m, t^d * (t^s * x s -
        (1-t) * ∑ q ∈ range Q, t^q * (t^s * u q s)) := by
      refine sum_congr rfl fun s _ => ?_
      have he : (∑ q ∈ range Q, t^q * (t^s * u q s)) =
          t^s * ∑ q ∈ range Q, t^q * u q s := by
        rw [mul_sum]
        exact sum_congr rfl fun q _ => mul_left_comm _ _ _
      rw [he, pow_add]
      ring
    _ = _ := by
      rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_comm]
      simp only [mul_sum]

variable {k B ι I : Type} [Field k] [Ring B] [Algebra k B] {m : ℕ}

theorem sum_bill (F : Flag k B) (t : ℚ) (a : I → ℕ) (U : I → ℕ → Flag k B)
    (Q : ℕ) (i : I) {N : ℕ} (hN : a i + m + Q ≤ N) :
    (∑ s : Fin m, mass t N (bill F a U Q (i,s))) =
      t^(a i) * (sz F t m F - (1-t) * ∑ q ∈ range Q, t^q * sz F t m (U i (q+1))) := by
  let x := width F F
  let u := fun q => width F (U i (q+1))
  let f := fun s => t^(a i+s) * (x s - (1-t) * ∑ q ∈ range Q, t^q * u q s)
  refine Eq.trans ?_ (show (∑ s ∈ range m, f s) = _ from interchange t (a i) m Q x u)
  rw [← Fin.sum_univ_eq_sum_range f]
  refine sum_congr rfl fun s _ => ?_
  exact mass_charge t (a i+s.val) Q (x s.val) (fun q => u q s.val) (by omega)

theorem total [Fintype I] [FiniteDimensional k B] [Fintype ι] {F : Flag k B} {t : ℚ}
    (hf : Filtered F) (hm : F m = ⊥) (ht : 0 < t) (ht' : t < 1)
    (tag a : I → ℕ) (b : I → ι → B) (ha : ∀ i, 0 < a i)
    (hb : ∀ i h, b i h ∈ F (a i-1)) (Q : ℕ)
    (U : I → ℕ → Flag k B) (hu : ∀ i q, q < Q → U i (q+1) ≤ Stock F tag a b i (q+1)) :
    cost F (⨆ i, row k (b i)) t m ≤
      ∑ i, t^(a i) * (sz F t m F - (1-t) *
        ∑ q ∈ range Q, t^q * sz F t m (U i (q+1))) := by
  let N := m + (∑ i, a i) + Q
  rw [cost, ← mass_end t (hf.seen_end hm _) N (by unfold N; omega)]
  apply (mass_mono ht ht' N (at_cutoff hf hm tag a b ha hb Q hu)).trans
  rw [mass_sum t N univ (bill F a U Q (m:=m)), Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => le_of_eq (sum_bill F t a U Q i ?_)
  have hi : a i ≤ ∑ j, a j := single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold N
  omega

end
end UnitDistance.Ihara.Three.Visibility
