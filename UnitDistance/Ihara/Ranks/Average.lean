module

public import UnitDistance.Ihara.Ranks.Layers

@[expose] public section

/-! Averaging cumulative ranks, including the terminal weight.
The variable u records the actual multiplication rank of one letter. -/

namespace UnitDistance.Ihara.Ranks
open Module Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {k B ι : Type*} [Field k] [Ring B] [Algebra k B]

open _root_.Ihara
variable {F : ℕ → Submodule k B} {x : B} {r s : ι → B} {m : ℕ} {t : ℚ}

theorem mass_sub (t : ℚ) (n : ℕ) (a b : ℕ → ℚ) :
    mass t n (fun i => a i - b i) = mass t n a - mass t n b := by
  simp only [mass,mul_sub,sum_sub_distrib]
  ring

theorem mass_shift {a : ℕ → ℚ} (h0 : a 0 = 0) (h : Stable a m)
    (i N : ℕ) (hN : m+i ≤ N) :
    mass t N (fun n => a (n-i)) = t^i * mass t m a := by
  have hd : Stable (fun n => a (n-i)) (m+i) := by
    intro n hn
    change a (n+1-i) = _
    rw [show n+1-i=n-i+1 by omega]
    exact h _ (by omega)
  rw [mass_end t hd _ hN,mass_delay _ _ _ h0]

theorem Filtered.end_le (hf : Filtered F) (hm : F m = ⊥) {n : ℕ} (hn : m ≤ n) :
    F n = ⊥ := le_bot_iff.mp ((hf.anti hn).trans hm.le)

theorem Filtered.size_end (hf : Filtered F) (hm : F m = ⊥) : Stable (size F) m := by
  intro n hn
  rw [size,size,hf.end_le hm hn,hf.end_le hm (Nat.le_succ_of_le hn)]

theorem Filtered.seen_end (hf : Filtered F) (hm : F m = ⊥) (U : Submodule k (ι → B)) :
    Stable (seen F U) m := by
  intro n hn
  have h : W F (n+1) = W F n (ι:=ι) := by
    rw [W,W,hf.end_le hm hn,hf.end_le hm (Nat.le_succ_of_le hn)]
  unfold seen
  rw [h]

theorem size_nonneg (F : ℕ → Submodule k B) (n : ℕ) : 0 ≤ size F n := by
  unfold size; positivity

theorem mass_eq (F : ℕ → Submodule k B) (ht : 0 < t) (m : ℕ) :
    mass t m (size F) = t * hilbert F t m := by
  rw [hilbert,mul_div_cancel₀ _ ht.ne']

theorem hilbert_nonneg (F : ℕ → Submodule k B) (ht : 0 < t) (ht' : t < 1) (m : ℕ) :
    0 ≤ hilbert F t m := by
  have h := mass_mono ht ht' m (a:=fun _ => 0) (size_nonneg F)
  rw [mass_eq F ht] at h
  exact nonneg_of_mul_nonneg_right (by simpa [mass] using h : 0 ≤ t * hilbert F t m) ht

variable [FiniteDimensional k B]

omit [FiniteDimensional k B] in
theorem Filtered.step_end (hf : Filtered F) (hm : F m = ⊥) (hx : x ∈ F 1) : Stable (step F x) m := by
  have hz (i : ℕ) (hi : m ≤ i) : step F x i = 0 := by
    cases i with
    | zero => rfl
    | succ i =>
      rw [step,hf.end_le hm (Nat.le_succ_of_le hi)]
      have he : (F i).map (LinearMap.mulRight k x) ≤ (⊥ : Submodule k B) := by
        rintro _ ⟨y,hy,rfl⟩
        have hh := hf.mul hy hx
        rw [hf.end_le hm hi] at hh
        exact hh
      rw [sup_eq_left.mpr he,sub_self]
  exact fun n hn => (hz _ (Nat.le_succ_of_le hn)).trans (hz n hn).symm

theorem Filtered.size_zero (hf : Filtered F) : size F 0 = 0 := by
  rw [size_eq,hf.whole,dim_top,sub_self]

theorem step_bound (hf : Filtered F) (hm : F m = ⊥)
    (ht : 0 < t) (ht' : t < 1) (hx : x ∈ F 1) (hs : x*x ∈ F 3) :
    (1+t) * mass t m (step F x) ≤ (1-t) * t * hilbert F t m := by
  have h (n) : step F x (n-1) + step F x n ≤ size F n - size F (n-1) := by
    cases n with
    | zero => simp [step]
    | succ n => exact chain hf hx hs n
  have H := mass_mono ht ht' (m+1) h
  rw [mass_add,mass_sub,mass_late _ _ _ (by rfl),mass_end t (hf.step_end hm hx) (m+1) (by omega),
    mass_late _ _ _ hf.size_zero,mass_end t (hf.size_end hm) _ (by omega),mass_eq F ht] at H
  linarith only [H]

variable [Fintype ι]

theorem cost_mono (ht : 0 < t) (ht' : t < 1)
    {U V : Submodule k (ι → B)} (h : U ≤ V) : cost F U t m ≤ cost F V t m :=
  mass_mono ht ht' m (seen_mono h)

theorem square_paid (hf : Filtered F) (hm : F m = ⊥)
    (ht : 0 < t) (ht' : t < 1) (hr : Square F x r) :
    cost F (row k r) t m ≤ t^3 * hilbert F t m + t * mass t m (step F x) := by
  have h := mass_mono ht ht' (m+2) (square_rank hf hr)
  rw [mass_end t (hf.seen_end hm _) _ (by omega),mass_add,mass_delay _ _ _ hf.size_zero,
    mass_shift (by rfl) (hf.step_end hm hr.degree) 1 _ (by omega),mass_eq F ht] at h
  unfold cost
  linarith only [h]

theorem outer_paid (hf : Filtered F) (hm : F m = ⊥)
    (ht : 0 < t) (ht' : t < 1) {l : ℕ} (hs : Outer F x r s l) :
    cost F (row k r ⊔ row k s) t m - cost F (row k r) t m ≤
      t^l * (hilbert F t m - mass t m (step F x)) := by
  have h := mass_mono ht ht' (m+l) (outer_rank hf hs)
  rw [mass_sub,mass_sub,mass_end t (hf.seen_end hm _) _ (by omega),
    mass_end t (hf.seen_end hm (row k r)) (m+l) (by omega),
    mass_shift hf.size_zero (hf.size_end hm) (l-1) _ (by omega),
    mass_delay _ _ _ (by rfl),mass_eq F ht] at h
  have hl := hs.positive
  rw [← mul_assoc,← pow_succ,show l-1+1=l by omega,← mul_sub] at h
  exact h

end
end UnitDistance.Ihara.Ranks
