module

public import UnitDistance.Ihara.Three.Flags
public import UnitDistance.Ihara.Ranks.Shapes

@[expose] public section

/-! # Cubic multiplier from a quartic relation

A fourth iterated commutator with a letter is the commutator with its
fourth power in characteristic two. This moves a cubic multiple of the
derivative of an outer bracket onto the derivative of a quartic relation.
-/

namespace UnitDistance.Ihara.Eight
open Three (Flag bracket)
open UnitDistance.BinaryTower.Presentation (Free X level eval mul down all_words)
open Ranks (Filtered D D_product mem_W)
set_option autoImplicit false
noncomputable section

variable {K B ι : Type} [Field K] [Ring B] [Algebra K B]

section Brackets

private theorem bracket_sq [CharP B 2] (a v : B) :
    bracket a (bracket a v) = bracket (a^2) v := by
  simp only [bracket, CharTwo.sub_eq_add, mul_add, add_mul, pow_two, mul_assoc]
  rw [add_assoc, ← add_assoc (a * (v * a)), CharTwo.add_self_eq_zero, zero_add]

theorem bracket_four [CharP B 2] (a v : B) :
    bracket a (bracket a (bracket a (bracket a v))) = bracket (a^4) v := by
  rw [bracket_sq, bracket_sq a v, bracket_sq, ← pow_mul]

private theorem sub_right (a u v : B) :
    bracket a (u-v) = bracket a u - bracket a v := by
  rw [bracket, bracket, bracket, mul_sub, sub_mul, sub_sub_sub_comm]

private theorem sub_left (a u v : B) :
    bracket (u-v) a = bracket u a - bracket v a := by
  rw [bracket, bracket, bracket, mul_sub, sub_mul, sub_sub_sub_comm]

variable {F : Flag K B}

private theorem br_mem (hf : Filtered F) {a v : B} {i j : ℕ}
    (ha : a ∈ F i) (hv : v ∈ F j) : bracket a v ∈ F (i+j) := by
  refine (F _).sub_mem (hf.mul ha hv) ?_
  rw [Nat.add_comm]
  exact hf.mul hv ha

theorem anchor_error [CharP B 2] (hf : Filtered F) {a v P Q : B} {e : ℕ}
    (ha : a ∈ F 1) (hv : v ∈ F e) (hQ : Q - bracket a v ∈ F (e+2))
    (hP : P - a^4 ∈ F 5) :
    bracket a (bracket a (bracket a Q)) - bracket P v ∈ F (e+5) := by
  have h₁ := br_mem hf ha (br_mem hf ha (br_mem hf ha hQ))
  have h₂ := br_mem hf hP hv
  rw [sub_right, sub_right, sub_right, bracket_four, show 1+(1+(1+(e+2))) = e+5 by omega] at h₁
  rw [sub_left, show 5+e = e+5 by omega] at h₂
  simpa only [sub_sub_sub_cancel_right] using (F _).sub_mem h₁ h₂

end Brackets

variable [Algebra (ZMod 2) B] {y : ι → B}

private theorem bracket_derivative {a u : Free ι}
    (ha : a ∈ level X 1) (hu : u ∈ level X 1) (h0 : eval y u = 0) :
    bracket a u ∈ level X 1 ∧ eval y (bracket a u) = 0 ∧
      D y (bracket a u) = eval y a • D y u := by
  refine ⟨down X (show 1 ≤ 1+1 by decide) ((level X _).sub_mem (mul ha hu) (mul hu ha)),
    by simp [bracket, h0], ?_⟩
  funext j
  rw [bracket, map_sub, Pi.sub_apply, D_product _ _ hu, D_product _ _ ha,
    h0, zero_mul, sub_zero]
  rfl

/-- The two free equations must vanish under evaluation. No vanishing
hypothesis on the inner coefficient v is necessary. -/
theorem anchor_derivative {F : Flag K B} (hf : Filtered F) (hy : ∀ j, y j ∈ F 1)
    {a v P Q : Free ι} {e : ℕ}
    (ha : a ∈ level X 1) (hv : v ∈ level X e) (hv₁ : v ∈ level X 1)
    (hQ : Q - bracket a v ∈ level X (e+2)) (hP : P - a^4 ∈ level X 5)
    (hQ₁ : Q ∈ level X 1) (hP₁ : P ∈ level X 1)
    (hQ₀ : eval y Q = 0) (hP₀ : eval y P = 0) :
    (eval y a)^3 • D y Q + eval y v • D y P ∈ Ranks.W F (e+4) := by
  let _ : CharP (Free ι) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (Free ι)).injective 2
  have hg : Filtered (level (X : ι → Free ι)) := ⟨down X, all_words _, fun h g => mul h g⟩
  have he := anchor_error hg ha hv hQ hP
  obtain ⟨h₁, z₁, d₁⟩ := bracket_derivative ha hQ₁ hQ₀
  obtain ⟨h₂, z₂, d₂⟩ := bracket_derivative ha h₁ z₁
  have d₃ := (bracket_derivative ha h₂ z₂).2.2
  have d₄ := (bracket_derivative hv₁ hP₁ hP₀).2.2
  have hh : D y (bracket a (bracket a (bracket a Q)) - bracket P v) =
      (eval y a)^3 • D y Q + eval y v • D y P := by
    rw [map_sub, d₃, d₂, d₁, show bracket P v = -bracket v P by rw [bracket, bracket, neg_sub],
      map_neg, d₄, sub_neg_eq_add, ← mul_smul, ← mul_smul, pow_succ, pow_two]
  rw [← hh]
  exact mem_W.mpr (hf.D_mem hy he)

end
end UnitDistance.Ihara.Eight
