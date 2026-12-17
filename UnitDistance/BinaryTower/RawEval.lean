module

public import UnitDistance.BinaryTower.CodedBase

@[expose] public section

/-!
# Meaning of the raw coefficient calculation

The 5-bit alphabet covers all weights less than 2^32. The exponents
in the certificate are much smaller. A request of order zero stands
for the original series. Positive requests use Taylor orders that are
powers of two. For both kinds the recursion computes the actual
coefficient modulo the next filtration step.
-/
namespace UnitDistance.BinaryTower.Trace.Raw.Code
open Slope
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable {R : Type*} [Ring R] [CharP R 2] {x : ℕ → R} {W : ℕ → AddSubgroup R}
    {a b n : ℕ}

def leading (x : ℕ → R) (a b : ℕ) := if a &&& b = 0 then 0 else pc x b

theorem actual_eq (x : ℕ → R) (ha : Single a) (h : base a b n = none) :
    actual x a b = leading x a b + resto x (if a=0 then low b else a) b := by
  obtain ⟨hb,_,_,he⟩ := base_missing ha h
  by_cases h0 : a=0
  · rw [h0,actual_zero,leading,Nat.zero_and,ite_eq_left rfl,zero_add,ite_eq_left rfl,
      pc_pos x hb,ite_eq_right (he h0)]
  rw [actual_pos (Nat.pos_of_ne_zero h0),qc_pos x a hb,ite_eq_right h0,leading]
  by_cases ht : a &&& b = 0
  · rw [ite_eq_left ht,ite_eq_right (fun hh => (active ha h0).mp hh ht)]
  rw [ite_eq_right ht,ite_eq_left ((active ha h0).mpr ht)]

def Accurate (W : ℕ → AddSubgroup R) (x : ℕ → R) (P : Oracle) (d : ℕ) : Prop :=
  ∀ a b n, Single a → b < 2^32 → rank a b < d → Realizes W x n (P a b n) (actual x a b)

theorem expand_sound (g : Weights W x) {P : Oracle} {d : ℕ} (ih : Accurate W x P d)
    (ha : Single a) (hu : b < 2^32) (hr : rank a b < d+1)
    (h : base a b n = none) : Realizes W x n (expand P a b n) (actual x a b) := by
  obtain ⟨_,hf,hs,_⟩ := base_missing ha h
  rw [actual_eq x ha h,expand]
  refine Realizes.append ?_ (convolution g P _ b n hf ?_ ?_)
  · unfold leading
    split
    · exact Realizes.nil
    next he =>
      have h0 : a ≠ 0 := by rintro rfl; simp at he
      rw [← actual_zero]
      exact ih _ _ _ (Or.inl rfl) hu (by simp [rank,h0] at hr ⊢; omega)
  · intro i j hi
    rw [← actual_pos hf]
    exact ih _ _ _ hs (by omega) (by unfold rank at *; split_ifs <;> omega)
  · intro i j hi
    rw [← actual_zero]
    exact ih _ _ _ (Or.inl rfl) (by omega) (by unfold rank at *; split_ifs <;> omega)

theorem raw_accurate (g : Weights W x) (d : ℕ) : Accurate W x (raw d) d := by
  induction d with
  | zero => intro a b n ha hu hd; omega
  | succ d ih =>
    intro a b n ha hu hd
    rw [raw]
    dsimp only
    cases h : base a b n with
    | none => exact expand_sound g ih ha hu hd h
    | some p => exact base_sound g hu h

theorem raw_value (g : Weights W x) (i b n d : ℕ) (hu : b < 2^32)
    (hd : rank (2^i) b < d) :
    evaluate x (raw d (2^i) b n) - value (series x) (2^i) b ∈ W (n+1) := by
  have hh := (raw_accurate g d _ _ n (.inr ⟨i,rfl⟩) hu hd).correct
  rw [actual_pos (by positivity : 0 < 2^i),← qc_value x (by positivity : 0 < 2^i)] at hh
  exact hh

theorem checked_value {R : Type} [Ring R] [CharP R 2] {x : ℕ → R} {W : ℕ → AddSubgroup R}
    {T : Tree} (g : Weights W x) (h : Correct T)
    {i b n : ℕ} {p : Poly} (hp : T.get (2^i) b n = some p) (hu : b < 2^32) :
    evaluate x p - value (series x) (2^i) b ∈ W (n+1) := by
  have he := h.agrees (rank (2^i) b + 1) _ _ _ _ (Nat.lt_succ_self _) hp
  have hv : evaluate x p = evaluate x (raw (rank (2^i) b + 1) (2^i) b n) :=
    he R twice (read x)
  rw [hv]
  exact raw_value g _ _ _ _ hu (Nat.lt_succ_self _)

end
end UnitDistance.BinaryTower.Trace.Raw.Code
