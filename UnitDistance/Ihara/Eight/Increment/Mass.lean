module

public import UnitDistance.Ihara.Eight.Increment.Rank
public import UnitDistance.Ihara.Three.Visibility.Weighted
public import UnitDistance.Ihara.Three.Size

@[expose] public section

/-!
# Finite summation with a permanent discount

At depth s use the actual dimension hidden by the kernel for Q consecutive
cutoffs starting at d+s. After these cutoffs still subtract the dimension
hidden forever. This is exact as soon as d+Q reaches the filtration end.
-/

namespace UnitDistance.Ihara.Eight.Increment
open _root_.Ihara Three Ranks Finset
open Three.Visibility (charge mass_charge width bill sum_bill)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K B ι : Type} [Field K] [Ring B] [Algebra K B]

def estimate (F : Flag K B) (R : Submodule K (ι → B)) (b : ι → B)
    (d L Q : ℕ) (s : Fin L) (n : ℕ) : ℚ :=
  bill F (fun _ : Unit => d) (fun _ => Delay F R b d) Q ((),s) n -
    charge (d+s.val+Q) 0 (width F (Delay F R b d L) s.val) (fun _ => 0) n

variable {F : Flag K B} {R : Submodule K (ι → B)} {b : ι → B} {L d : ℕ} {t : ℚ}

theorem compare_step [FiniteDimensional K B] (hf : Filtered F) (hm : F L = ⊥)
    (hr : RowStable R) (hd : 0 < d) (hb : b ∈ R ⊔ Ranks.W F (d-1))
    (Q : ℕ) (s : Fin L) (n : ℕ) :
    step F (kernel F R b n) s.val ≤ estimate F R b d L Q s n ∧
      (L ≤ d+Q → step F (kernel F R b n) s.val = estimate F R b d L Q s n) := by
  by_cases hn : d+s.val ≤ n
  · by_cases hw : n < d+s.val+Q
    · have he : hidden F (kernel F R b n) s.val =
          Delay F R b d (n-(d+s.val)+1) s.val := by
        rw [delay_eq hf, show d+s.val+(n-(d+s.val)+1)-1 = n by omega]
      simp only [step,he,estimate,bill,charge,ite_eq_left hn,ite_eq_left hw,
        ite_eq_right (not_le.mpr hw),sub_zero,width,sub_sub_sub_cancel_right]
      exact ⟨le_rfl,fun _ => trivial⟩
    · have hp : Delay F R b d L s.val ≤ hidden F (kernel F R b n) s.val := by
        rw [← show d+s.val+(n-(d+s.val)+1)-1 = n by omega, ← delay_eq hf]
        exact delay_permanent hf hm hd _
      simp only [estimate,bill,charge,ite_eq_left hn,ite_eq_right hw,
        ite_eq_left (le_of_not_gt hw),Nat.add_zero,width,sub_sub_sub_cancel_right,step]
      refine ⟨sub_le_sub_left (dim_mono hp) _,fun hQ => ?_⟩
      rw [delay_eq hf,kernel,kernel,terminal hf hm (show L ≤ n by omega),
        terminal hf hm (show L ≤ d+s.val+L-1 by omega)]
  · rw [early hf hr hb (lt_of_not_ge hn)]
    simp [estimate,bill,charge,hn,show ¬ d+s.val+Q ≤ n by omega]

theorem mass_gain (hf : Filtered F) (hm : F L = ⊥) (R : Submodule K (ι → B))
    (b : ι → B) (t : ℚ) {N : ℕ} (hN : L ≤ N) :
    mass t N (gain F R b) = inc F R b t L := by
  unfold gain inc cost
  rw [mass_sub, mass_end t (hf.seen_end hm _) N hN, mass_end t (hf.seen_end hm _) N hN]

private theorem mass_tail (F U : Flag K B) (t : ℚ) (L d Q : ℕ)
    {N : ℕ} (hN : d+L+Q ≤ N) :
    (∑ s : Fin L, mass t N (charge (d+s.val+Q) 0 (width F U s.val) (fun _ => 0))) =
      t^d * (t^Q * sz F t L U) := by
  change _ = t^d * (t^Q * ∑ s ∈ range L, t^s * width F U s)
  rw [← Fin.sum_univ_eq_sum_range (fun s => t^s * width F U s),mul_sum,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [mass_charge t _ _ _ _ (by omega)]
  simp only [range_zero,sum_empty,mul_zero,sub_zero,pow_add]
  ring

theorem mass_estimate [FiniteDimensional K B] (hf : Filtered F) (hm : F L = ⊥) (ht : 0 < t)
    (R : Submodule K (ι → B)) (b : ι → B) (d Q : ℕ) {N : ℕ} (hN : d+L+Q ≤ N) :
    mass t N (fun n => ∑ s : Fin L, estimate F R b d L Q s n) =
      t^d * (hilbert F t L - (1-t) *
        (∑ q ∈ range Q, t^q * sz F t L (Delay F R b d (q+1))) -
        t^Q * sz F t L (Delay F R b d L)) := by
  rw [mass_sum t N univ (estimate F R b d L Q)]
  unfold estimate
  simp only [mass_sub,sum_sub_distrib]
  rw [sum_bill F t (fun _ : Unit => d) (fun _ => Delay F R b d) Q () (m:=L) hN,
    mass_tail F _ t L d Q hN,sz_self hf ht hm,← mul_sub]

end
end UnitDistance.Ihara.Eight.Increment
