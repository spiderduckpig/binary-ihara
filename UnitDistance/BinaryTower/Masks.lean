module

public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Weighted unions of sets of binary masks

A mask requires some specified variables to be present. Its upward closure
is counted once in a union even if other masks are contained in it. Each
variable i has weight w i when present and weight one when absent.

The evaluator may run out of fuel. In that case it assigns zero to an
unresolved event, which preserves the direction of the bound.
-/

namespace UnitDistance.BinaryTower.Masks
set_option autoImplicit false
set_option maxHeartbeats 1300000

abbrev Family := List (List ℕ)

def Hit (M : Family) (s : Finset ℕ) : Prop :=
  ∃ m ∈ M, ∀ i ∈ m, i ∈ s

def Fits (M : Family) (s : Finset ℕ) : Prop :=
  ∀ m ∈ M, ∀ i ∈ m, i ∈ s

def miss (a : ℕ) (M : Family) : Family := M.filter fun m => decide (a ∉ m)
def takeBit (a : ℕ) (M : Family) : Family := M.map fun m => m.filter (· != a)

theorem miss_iff (a : ℕ) (M : Family) (s : Finset ℕ) (ha : a ∉ s) :
    Hit (miss a M) s ↔ Hit M s := by
  simp only [Hit, miss, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨m, ⟨h,_⟩, g⟩
    exact ⟨m,h,g⟩
  · rintro ⟨m, h, g⟩
    exact ⟨m, ⟨h, fun e => ha (g a e)⟩, g⟩

theorem takeBit_iff (a : ℕ) (M : Family) (s : Finset ℕ) :
    Hit (takeBit a M) s ↔ Hit M (insert a s) := by
  constructor
  · rintro ⟨m, h, g⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    refine ⟨u,hu,fun j hj => ?_⟩
    by_cases he : j = a
    · simp [he]
    · exact Finset.mem_insert_of_mem (g j (List.mem_filter.mpr ⟨hj, by simp [he]⟩))
  · rintro ⟨m,h,g⟩
    refine ⟨_, List.mem_map.mpr ⟨m,h,rfl⟩, fun j hj => ?_⟩
    simp only [List.mem_filter, bne_iff_ne] at hj
    exact (Finset.mem_insert.mp (g j hj.1)).resolve_left hj.2

theorem fits_split (a : ℕ) (M : Family) (s : Finset ℕ) (h : Fits M s) :
    Fits (miss a M) (s.erase a) ∧ Fits (takeBit a M) (s.erase a) := by
  constructor
  · intro m hm i hi
    simp only [miss, List.mem_filter, decide_eq_true_eq] at hm
    exact Finset.mem_erase.mpr ⟨fun he => hm.2 (he ▸ hi), h m hm.1 i hi⟩
  · intro m hm i hi
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
    simp only [List.mem_filter, bne_iff_ne] at hi
    exact Finset.mem_erase.mpr ⟨hi.2, h u hu i hi.1⟩

def rate (w : ℕ → ℚ) : ℕ → Family → ℚ
  | 0, _ => 0
  | _+1, [] => 0
  | _+1, ([] :: _) => 1
  | n+1, ((a :: u) :: M) =>
    let X := (a :: u) :: M
    if [] ∈ X then 1 else
      (rate w n (miss a X) + w a * rate w n (takeBit a X)) / (1+w a)

open scoped Classical

noncomputable def mass (w : ℕ → ℚ) (s : Finset ℕ) (M : Family) : ℚ :=
  ∑ u ∈ s.powerset, if Hit M u then ∏ i ∈ u, w i else 0

theorem mass_nonneg (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) (s : Finset ℕ) (M : Family) :
    0 ≤ mass w s M := by
  apply Finset.sum_nonneg
  intro u _
  split
  · exact Finset.prod_nonneg fun i _ => hw i
  · exact le_rfl

theorem mass_of_empty (w : ℕ → ℚ) (s : Finset ℕ) (M : Family) (h : [] ∈ M) :
    mass w s M = ∏ i ∈ s, (1 + w i) := by
  have hh (u : Finset ℕ) : Hit M u := ⟨[],h,by simp⟩
  simp only [mass, ite_eq_left (hh _), Finset.prod_one_add]

theorem mass_split (w : ℕ → ℚ) (s : Finset ℕ) (a : ℕ) (ha : a ∉ s) (M : Family) :
    mass w (insert a s) M = mass w s (miss a M) + w a * mass w s (takeBit a M) := by
  unfold mass
  rw [Finset.sum_powerset_insert ha, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro u hu
    have hn : a ∉ u := fun h => ha (Finset.mem_powerset.mp hu h)
    rw [miss_iff a M u hn]
  · apply Finset.sum_congr rfl
    intro u hu
    have hn : a ∉ u := fun h => ha (Finset.mem_powerset.mp hu h)
    rw [takeBit_iff, Finset.prod_insert hn]
    split <;> simp

/-- Soundness even if distinct minimal masks overlap. -/
theorem rate_sound (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) (n : ℕ)
    (M : Family) (s : Finset ℕ) (h : Fits M s) :
    rate w n M * (∏ i ∈ s, (1+w i)) ≤ mass w s M := by
  induction n generalizing M s with
  | zero => simpa only [rate, zero_mul] using mass_nonneg w hw s M
  | succ n ih =>
    match M with
    | [] => simpa only [rate, zero_mul] using mass_nonneg w hw s []
    | [] :: L => rw [rate, one_mul, mass_of_empty w s _ (by simp)]
    | (a :: u) :: L =>
      let X := (a :: u) :: L
      have ha : a ∈ s := h (a :: u) (by simp) a (by simp)
      rw [rate]
      split
      next e => rw [one_mul, mass_of_empty w s _ e]
      next =>
        obtain ⟨h₀,h₁⟩ := fits_split a X s h
        have hleft := ih _ _ h₀
        have hright := ih _ _ h₁
        have hz : 1+w a ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (hw a)).ne'
        have hm := mass_split w (s.erase a) a (Finset.notMem_erase a s) X
        rw [Finset.insert_erase ha] at hm
        rw [hm, ← Finset.mul_prod_erase s (fun i => 1+w i) ha,
          ← mul_assoc, div_mul_cancel₀ _ hz, add_mul, mul_assoc]
        exact add_le_add hleft (mul_le_mul_of_nonneg_left hright (hw a))

end UnitDistance.BinaryTower.Masks
