module

public import UnitDistance.Ihara.Higher.Restriction
public import UnitDistance.Ihara.Ranks.Average

@[expose] public section

/-!
# The weighted global inequality at a finite cutoff

At the last filtration level the quotient is the whole algebra. This
lets us replace the tail of the series by one term without changing
the shift or the contribution of the constant functions.
-/
namespace UnitDistance.Ihara.Higher
open Module Finset
open _root_.Ihara
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem mass_constant (t : ℚ) (m : ℕ) (c : ℚ) : mass t m (fun _ => c) = c := by
  induction m with
  | zero => simp [mass]
  | succ m ih => rw [mass_step,ih,sub_self,mul_zero,add_zero]

theorem mass_next {t : ℚ} (ht : 0 < t) {m : ℕ} {a : ℕ → ℚ}
    (h₀ : a 0 = 0) (hs : Stable a m) :
    mass t m (fun n => a (n+1)) = mass t m a / t := by
  apply (eq_div_iff ht.ne').mpr
  rw [← mass_end t hs (m+1) (Nat.le_succ m)]
  unfold mass
  rw [sum_range_succ']
  simp only [h₀,mul_zero,add_zero,pow_succ',mul_assoc,← mul_sum]
  ring

namespace Envelope
variable {k Γ I : Type} [Field k] [Group Γ] [TopologicalSpace Γ]
    {P : I → Type} [∀ i, Group (P i)] {T : Places Γ P}
    (C : Cover T 2) (M : ∀ i, Model k (P i))

def amount (t : ℚ) (m : ℕ) (i : I) : ℚ :=
  mass t m (fun n => finrank k (Request C M i n))

theorem amount_nonneg {t : ℚ} (ht : 0 < t) (ht' : t < 1) (m : ℕ) (i : I) :
    0 ≤ amount C M t m i := by
  rw [← mass_constant t m 0]
  exact mass_mono ht ht' m (fun n => Nat.cast_nonneg _)

abbrev H (t : ℚ) (m : ℕ) := Ranks.hilbert (F (q C.f M)) t m

variable [Fintype I] [∀ i, Fintype (P i)] [ContinuousMul Γ] [Algebra (ZMod 2) k]

theorem budget {c : ℕ} (h : Loss c (resScalar k T.r T.continuous))
    (h₂ : ScalarH2 k Γ) (no : ¬ ∃ D : Cover T 2, C.Larger D)
    {t : ℚ} (ht : 0 < t) (ht' : t < 1) {m : ℕ} (hm : Nat.card C.G ≤ m) :
    (∑ i, amount C M t m i) + 1 ≤ H C M t m + (c : ℚ) * (t * H C M t m) := by
  let b := Ranks.size (F (q C.f M))
  let a := fun (i : I) (n : ℕ) => (finrank k (Request C M i n) : ℚ)
  have hw (n : ℕ) : (∑ i, a i n) + 1 ≤ b (n+1) + (c : ℚ) * b n := by
    unfold a b Ranks.size
    exact_mod_cast budget_nat C M h h₂ no n
  have hl := mass_mono ht ht' m hw
  have hf := filtered _ (onto C.f M)
  have h0 : b 0 = 0 := hf.size_zero
  have hs : Stable b m := hf.size_end (F_terminal _ C.isP hm)
  rw [mass_add,mass_sum _ _ _ a,mass_constant,mass_add,mass_next ht h0 hs,
    mass_scale,Ranks.mass_eq _ ht,mul_div_cancel_left₀ _ ht.ne'] at hl
  exact hl

end Envelope

/-- A single set of local prescriptions can depend on the desired
global order. It need only admit enlargement up to that order. -/
theorem past {Γ I : Type} [Group Γ] [TopologicalSpace Γ]
    {P : I → Type} [∀ i, Group (P i)] (T : Places Γ P) (N : ℕ)
    (step : ∀ C : Cover T 2, Nat.card C.G ≤ N → ∃ D : Cover T 2, C.Larger D) :
    ∃ C : Cover T 2, N < Nat.card C.G := by
  suffices ∀ j, j ≤ N → ∃ C : Cover T 2, j < Nat.card C.G from this N le_rfl
  intro j hj
  induction j with
  | zero => exact ⟨firstCover T 2,Nat.card_pos⟩
  | succ j ih =>
    obtain ⟨C,hC⟩ := ih (by omega)
    by_cases hc : Nat.card C.G ≤ N
    · obtain ⟨D,hd,_⟩ := step C hc
      rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card] at hd
      exact ⟨D,lt_of_le_of_lt hC hd⟩
    · exact ⟨C,by omega⟩

end
end UnitDistance.Ihara.Higher
