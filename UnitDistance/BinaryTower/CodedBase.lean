module

public import UnitDistance.BinaryTower.CodedSum

@[expose] public section

/-! Initial conditions for the coded recursion, including the one-letter
values on the diagonal and zero coefficients at the least set bit. -/
namespace UnitDistance.BinaryTower.Trace.Raw.Code
open Slope
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

variable {R : Type*} [Ring R] {x : ℕ → R} {W : ℕ → AddSubgroup R}
    {a b n : ℕ} {p : Poly}

def actual (x : ℕ → R) (a b : ℕ) := if a=0 then pc x b else qc x a b

theorem actual_zero : actual x 0 b = pc x b := by rw [actual,ite_eq_left rfl]
theorem actual_pos (ha : 0 < a) : actual x a b = qc x a b := by rw [actual,ite_eq_right ha.ne']

theorem initial : Realizes W x n (if a=0 then [1] else []) (actual x a 0) := by
  split
  next ha =>
    rw [ha,actual_zero,pc_zero]
    apply Realizes.of_eq
    · simp only [List.mem_singleton]
      rintro _ rfl
      unfold Good
      decide +kernel
    simp [evaluate,read,letters,len,unpack]
  next ha =>
    rw [actual_pos (Nat.pos_of_ne_zero ha),qc_zero]
    exact Realizes.nil

theorem at_letter (hb : 0 < b) (he : b = low b) (hu : b < 2^32) :
    Realizes W x n [32+b.log2] (pc x b) := by
  have hl : b.log2 < 32 := Nat.lt_of_not_ge (fun h => hu.not_ge ((Nat.le_log2 hb.ne').mp h))
  rw [pc_pos x hb,ite_eq_left he]
  apply Realizes.of_eq
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact (letter hl).1
  exact evaluate_letter hl

theorem qc_normal (x : ℕ → R) [CharP R 2] (hb : 0 < b) (he : b ≠ low b) :
    qc x (low b) b = 0 := by
  rw [← qc_value x (low_pos hb.ne'),normalized x hb he]

variable [CharP R 2]

theorem base_sound (g : Weights W x) (hu : b < 2^32) (h : base a b n = some p) :
    Realizes W x n p (actual x a b) := by
  unfold base at h
  split at h
  next he =>
    cases h
    rw [he]
    exact initial
  next hn =>
    have hb := Nat.pos_of_ne_zero hn
    split at h
    next he =>
      cases h
      rcases he with rfl|he
      · apply Realizes.zero
        rw [actual]
        split
        · exact g.anti (ones_pos hb) (g.both _).1
        exact g.aug _ _
      rw [actual_pos (by omega : 0 < a),qc_lt x he]
      exact Realizes.nil
    next _ =>
      split at h
      next he =>
        cases h
        rw [he.1,actual_zero]
        exact at_letter hb he.2 hu
      next _ =>
        split at h
        next he =>
          cases h
          rw [actual_pos (Nat.pos_of_ne_zero he.1)]
          split
          next ha =>
            rw [ha,qc_diag x hb]
            exact at_letter hb (ha.symm.trans he.2) hu
          next ha =>
            rw [he.2,qc_normal x hb (by omega)]
            exact Realizes.nil
        contradiction

def Single (a : ℕ) : Prop := a=0 ∨ ∃ i, a=2^i

theorem active {a b : ℕ} (ha : Single a) (h : a ≠ 0) :
    bit a b ↔ a &&& b ≠ 0 := by
  rcases ha with hz|⟨i,rfl⟩
  · contradiction
  rw [bit,Nat.and_comm b,Nat.two_pow_and]
  cases he : b.testBit i <;> simp [he,pow_ne_zero,Ne.symm (pow_ne_zero i (by decide : (2:ℕ)≠0))]

theorem base_missing (ha : Single a) (h : base a b n = none) :
    0 < b ∧ 0 < (if a=0 then low b else a) ∧ Single (if a=0 then low b else a) ∧
    (a=0 → b ≠ low b) := by
  have hb : 0 < b := by
    by_contra! hn
    simp [base,show b=0 by omega] at h
  refine ⟨hb,?_,?_,?_⟩
  · split
    · exact low_pos hb.ne'
    omega
  · split
    · exact .inr (low_bit hb).2
    exact ha
  · intro h0 he
    unfold base at h
    split_ifs at h <;> first | contradiction | tauto

end
end UnitDistance.BinaryTower.Trace.Raw.Code
