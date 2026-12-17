module

public import UnitDistance.BinaryTower.ExtendedSpace
public import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section

/-! Extension of the multiplicative filtration and invertibility of the
assembled solution at every shift after every embedding. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open PowerSeries Weights Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable {R : Type*} [Ring R] {I : Type*} [Fintype I] {M A : Type*} [Field M]
    [Ring A] [Algebra M A] (b : Frame I R) (ι : R →+* A)
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L N : ℕ}

theorem ext_mul (g : Weights W x) {i j : ℕ} {u v : A}
    (hu : u ∈ extSpace M ι (W i)) (hv : v ∈ extSpace M ι (W j)) :
    u * v ∈ extSpace M ι (W (i+j)) := by
  induction hu, hv using Submodule.span_induction₂ with
  | mem_mem _ _ ha hb =>
    obtain ⟨a,ha,rfl⟩ := ha
    obtain ⟨c,hc,rfl⟩ := hb
    rw [← map_mul]
    exact base_mem ι M (g.mul ha hc)
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
  | add_right _ _ _ _ _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
  | smul_left _ _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  | smul_right _ _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

theorem ext_nil (g : Weights W x) (hl : W (L+1) = ⊥)
    {u : A} (hu : u ∈ extSpace M ι (W 1)) : IsNilpotent u := by
  have he (n : ℕ) : u^n ∈ extSpace M ι (W n) := by
    induction n with
    | zero => rw [pow_zero,← map_one ι]; exact base_mem ι M g.unit
    | succ n ih => rw [pow_succ]; exact ext_mul ι g ih hu
  have hh := he (L+1)
  have hs : extSpace M ι (W (L+1)) = ⊥ := by
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change a ∈ W (L+1) at ha
    rw [hl,AddSubgroup.mem_bot] at ha
    simp [ha]
  rw [hs,Submodule.mem_bot] at hh
  exact ⟨_,hh⟩

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
    (e : PowerSeries k →+* K) (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (v : field F e x N →+* M) [CharP M 2] [CharP R 2]

theorem constant_point (g : Weights W x) (j : ℕ) (f : R →+ k) (h : kills W f 1) :
    point e hN hx v j f = atom 1 1 f := by
  have he : scalar (shiftLetters x j) f = PowerSeries.C (f 1) := by
    ext i
    rw [scalar,coeff_mk,coeff_C]
    split
    · subst i; rw [pc_zero]
    · exact h _ ((g.shifted j).anti (ones_pos (by omega)) ((g.shifted j).both i).1)
  have hu : readAt F e hN hx j f = if f 1 = 1 then 1 else 0 := by
    apply Subtype.ext
    change e (scalar (shiftLetters x j) f) = _
    rcases binary (f 1) with ha|ha <;> simp [he,ha]
  rw [atom_apply]
  change v (readAt F e hN hx j f) = _
  rw [hu]
  split <;> simp

theorem solution_mem (g : Weights W x) (j : ℕ) :
    solution b ι e hN hx v j - 1 ∈ extSpace M ι (W 1) := by
  have h := pack_mem b ι (W 1) (point e hN hx v j - atom 1 1) (fun f hf =>
    sub_eq_zero.mpr (constant_point e hN hx v g j f hf))
  rw [map_sub,pack_atom,one_smul,map_one] at h
  exact h

theorem solution_unit (g : Weights W x) (hl : W (L+1) = ⊥) (j : ℕ) :
    IsUnit (solution b ι e hN hx v j) := by
  have h := ext_nil ι g hl (solution_mem b ι e hN hx v g j)
  simpa using h.isUnit_add_one

end
end UnitDistance.BinaryTower.Slope.Coordinates
