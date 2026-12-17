module

public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.Ramification.HilbertRamification.RamificationNumberFormula

@[expose] public section

/-!
# Bounding a local different from upper group orders

This argument uses the sum formula for the Herbrand function twice. A secant
starting at a nonnegative upper index has slope bounded by the order of the
group just *after* that index divided by the inertia order. At the end of
the filtration the same sum, minus the identity term, is Hilbert's sum.
Only upper bounds on the group orders are needed.
-/

noncomputable section
namespace UnitDistance.MixedTower.Local

open RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField

universe u v w x

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
  {base : DVF.{u,v} K} {target : DVF.{w,x} L}
  [base.valuation.HasExtension target.valuation]
  [FiniteDimensional K L] [IsGalois K L]
  [Algebra.IsSeparable base.residueField target.residueField]
  (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u,v,w,x,x}
    base target)

local instance : Fintype Gal(L/K) := Fintype.ofFinite _

local notation "φ" => herbrandFunctionOfUniqueExtension h
local notation "ψ" => inverseHerbrandFunctionOfUniqueExtension h
local notation "U" => upperRamificationGroupOfUniqueExtension h
local notation "D" => lowerRamificationGroup h
local notation "i" => intrinsicRamificationNumberOfUniqueExtension h

omit [IsGalois K L] [Algebra.IsSeparable base.residueField target.residueField] in
theorem psi_zero : ψ 0 = 0 := by
  have hz : φ 0 = 0 := by simp
  simpa only [hz] using inverseHerbrandFunctionOfUniqueExtension_eta h 0

omit [IsGalois K L] [Algebra.IsSeparable base.residueField target.residueField] in
theorem psi_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ψ t := by
  simpa only [psi_zero] using (inverseHerbrandFunctionOfUniqueExtension_strictMono h).monotone ht

theorem sum_truncate_psi {t : ℝ} (ht : 0 ≤ t) :
    (∑ σ : Gal(L/K), truncateENatAtDVF (i σ) (ψ t + 1)) = Nat.card (D 0) * (t + 1) := by
  have hs : -1 ≤ ψ t := le_trans (by norm_num) (psi_nonneg h ht)
  have hr := herbrandFunctionOfUniqueExtension_eq_intrinsicRamificationNumber_sum h hs
  rw [herbrandFunctionOfUniqueExtension_psi,
    lowerRamificationFiltrationOfUniqueExtension_lower, Nat.cast_zero] at hr
  have hc : (Nat.card (D 0) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := D 0)).ne'
  field_simp at hr
  linarith

/-- The first integral lower group after the lower parameter. -/
abbrev after (t : ℝ) : Subgroup Gal(L/K) := D ((⌊ψ t⌋₊ + 1 : ℕ) : ℝ)

omit [IsGalois K L] [Algebra.IsSeparable base.residueField target.residueField] in
theorem after_card_le {t : ℝ} {n : ℕ} (hc : ∀ r > t, Nat.card (U r) ≤ n) :
    Nat.card (after h t) ≤ n := by
  have hs : ψ t < ((⌊ψ t⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  have hh := (herbrandFunctionOfUniqueExtension_strictMono h) hs
  rw [herbrandFunctionOfUniqueExtension_psi] at hh
  simpa only [upperRamificationGroupOfUniqueExtension_herbrandFunction] using hc _ hh

theorem outside_after {t : ℝ} (ht : 0 ≤ t) {σ : Gal(L/K)} (hout : σ ∉ after h t) :
    ∃ n : ℕ, i σ = n ∧ (n : ℝ) ≤ ψ t + 1 := by
  change σ ∉ D ((⌊ψ t⌋₊ + 1 : ℕ) : ℝ) at hout
  rw [mem_lowerRamificationGroup_nat_iff_intrinsicRamificationNumberOfUniqueExtension_ge,
    not_le] at hout
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hout)
  rw [← hn] at hout
  have hn' : n ≤ ⌊ψ t⌋₊ + 1 := Nat.le_of_lt_succ (by exact_mod_cast hout)
  refine ⟨n, hn.symm, ?_⟩
  have hn'' : (n : ℝ) ≤ ⌊ψ t⌋₊ + (1 : ℝ) := by exact_mod_cast hn'
  linarith [Nat.floor_le (psi_nonneg h ht)]

theorem truncate_diff_le (n : ℕ∞) {a b : ℝ} (hab : a ≤ b) :
    truncateENatAtDVF n b - truncateENatAtDVF n a ≤ b - a := by
  induction n using ENat.recTopCoe with
  | top => simp
  | coe m =>
    simp only [truncateENatAtDVF_coe]
    rcases le_total (m : ℝ) a with hm|hm
    · rw [min_eq_left (hm.trans hab), min_eq_left hm]
      linarith
    · rw [min_eq_right hm]
      linarith [min_le_right (m : ℝ) b]

theorem psi_increment {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {n : ℕ}
    (hc : ∀ r > a, Nat.card (U r) ≤ n) :
    Nat.card (D 0) * (b-a) ≤ n * (ψ b - ψ a) := by
  classical
  have hs := (inverseHerbrandFunctionOfUniqueExtension_strictMono h).monotone hab
  let S := after h a
  calc
    _ = (∑ σ : Gal(L/K), truncateENatAtDVF (i σ) (ψ b + 1)) -
        ∑ σ : Gal(L/K), truncateENatAtDVF (i σ) (ψ a + 1) := by
          rw [sum_truncate_psi h (ha.trans hab), sum_truncate_psi h ha]
          ring
    _ ≤ ∑ σ : Gal(L/K), if σ ∈ S then ψ b - ψ a else 0 := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_le_sum
          intro σ _
          split
          · simpa using truncate_diff_le (i σ) (add_le_add_left hs 1)
          · rename_i ho
            obtain ⟨m, hm, hm'⟩ := outside_after h ha ho
            rw [hm, truncateENatAtDVF_coe, truncateENatAtDVF_coe,
              min_eq_left hm', min_eq_left (hm'.trans (by linarith))]
            simp
    _ = Nat.card S * (ψ b - ψ a) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 2
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast after_card_le h hc)
      (sub_nonneg.mpr hs)

/-- The sum of the valuations of the nonidentity conjugate differences.
The identity number is infinite and contributes zero under `toNat`. -/
def hilbertSum : ℕ := ∑ σ : Gal(L/K), (i σ).toNat

theorem hilbertSum_of_after_bot {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ r > t, U r = ⊥) :
    (hilbertSum h : ℝ) + (ψ t + 1) = Nat.card (D 0) * (t + 1) := by
  classical
  have hb : after h t = ⊥ := by
    have hs := (herbrandFunctionOfUniqueExtension_strictMono h)
      (show ψ t < ((⌊ψ t⌋₊ + 1 : ℕ) : ℝ) by
        push_cast
        exact Nat.lt_floor_add_one _)
    rw [herbrandFunctionOfUniqueExtension_psi] at hs
    simpa only [upperRamificationGroupOfUniqueExtension_herbrandFunction] using hc _ hs
  rw [← sum_truncate_psi h ht]
  have heq : ψ t + 1 = ∑ σ : Gal(L/K), if σ = 1 then ψ t + 1 else 0 := by simp
  unfold hilbertSum
  conv_lhs => rw [Nat.cast_sum, heq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hσ : σ = 1
  · simp [hσ]
  · have hout : σ ∉ after h t := by simpa only [hb, Subgroup.mem_bot] using hσ
    obtain ⟨m, hm, hm'⟩ := outside_after h ht hout
    rw [hm, truncateENatAtDVF_coe, min_eq_left hm']
    simp [hσ]

theorem psi_one_ge : 1 ≤ ψ 1 := by
  have hc : ∀ r > (0 : ℝ), Nat.card (U r) ≤ Nat.card (D 0) := by
    intro r hr
    exact Nat.card_le_card_of_injective _
      (Subgroup.inclusion_injective (lowerRamificationGroup_antitone h (psi_nonneg h hr.le)))
  have hi := psi_increment h (by norm_num : (0:ℝ) ≤ 0) (by norm_num : (0:ℝ) ≤ 1) hc
  rw [psi_zero, sub_zero, sub_zero, mul_one] at hi
  exact (le_mul_iff_one_le_right (by exact_mod_cast (Nat.card_pos (α := D 0)) :
    (0:ℝ) < Nat.card (D 0))).mp hi

/-- All upper-order inputs for the mixed dyadic types. -/
structure Bounds (Q : Bool) : Prop where
  inertia : Nat.card (D 0) = if Q then 1024 else 256
  after_one : ∀ r > (1 : ℝ), Nat.card (U r) ≤ if Q then 64 else 16
  after_half : Q = true → ∀ r > (3 / 2 : ℝ), Nat.card (U r) ≤ 32
  after_two : ∀ r > (2 : ℝ), Nat.card (U r) ≤ 8
  after_three : ∀ r > (3 : ℝ), Nat.card (U r) ≤ 2
  after_four : ∀ r > (4 : ℝ), U r = ⊥

theorem hilbertSum_bound {Q : Bool} (b : Bounds h Q) :
    hilbertSum h ≤ if Q then 4454 else 1102 := by
  have he := b.inertia
  have h₁ := psi_one_ge h
  have h₂ := psi_increment h (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 3)
    b.after_two
  have h₃ := psi_increment h (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (3:ℝ) ≤ 4)
    b.after_three
  have h₄ := hilbertSum_of_after_bot h (by norm_num : (0:ℝ) ≤ 4) b.after_four
  cases Q
  · have hp := psi_increment h (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 2)
      b.after_one
    rw [he] at h₂ h₃ h₄ hp
    norm_num at h₁ h₂ h₃ h₄ hp ⊢
    exact_mod_cast (show (hilbertSum h : ℝ) ≤ 1102 by linarith)
  · have hp := psi_increment h (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 3 / 2)
      b.after_one
    have hq := psi_increment h (by norm_num : (0:ℝ) ≤ 3 / 2) (by norm_num : (3/2:ℝ) ≤ 2)
      (b.after_half rfl)
    rw [he] at h₂ h₃ h₄ hp hq
    norm_num at h₁ h₂ h₃ h₄ hp hq ⊢
    exact_mod_cast (show (hilbertSum h : ℝ) ≤ 4454 by linarith)

end UnitDistance.MixedTower.Local

