module

public import UnitDistance.Ihara.Wild.Odd
public import UnitDistance.BinaryTower.CyclingRing

@[expose] public section

/-!
# Leading forms of every sparse local relation

The quadratic relation at scale L starts with the square of the
translated letter at L. For positive j the least possible length is
the number of binary digits set in m. At this length the coefficient
is a commutator with the same translated letter.
-/

namespace UnitDistance.Ihara.Wild
open UnitDistance.BinaryTower
open Slope Slope.Weights Trace.Raw Finset
open Presentation Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 195000
set_option Elab.async false
noncomputable section

variable {R : Type} [Ring R] {W : ℕ → AddSubgroup R} {x : ℕ → R}
    {j m L d : ℕ} {C : Cut}

theorem leading_scale (g : Weights W x) (hm : 0 < m) (a n : ℕ) :
    qc x (2^n*a) (2^n*m) - qc (shiftLetters x n) a m ∈ W (ones m+1) := by
  induction n generalizing x with
  | zero => simp [show shiftLetters x 0 = x by rfl]
  | succ n ih =>
    have he : ones m + 1 ≤ extra (2^n*m) := by
      have hp : 0 < 2^n*m := by positivity
      have h := ones_add (2^n*m-1) 1
      rw [Nat.sub_add_cancel hp,times_power_ones,show ones 1=1 by decide +kernel] at h
      rw [extra]
      omega
    have h := (W _).add_mem (g.anti he ((g.scale (2^n*m)).2 (2^n*a))) (ih g.next)
    rw [sub_add_sub_cancel,shift_step] at h
    rwa [pow_succ',mul_assoc,mul_assoc]

theorem orbit_first [Algebra k R] (x : Fin (d+2) → R) (H i : ℕ) :
    orbit H x i - x (idx d i) ∈ level x 2 := by
  have hp (n : ℕ) : clock x ^ n - 1 ∈ level x 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h₀ := (level x 0).add_mem (down x (by decide : 0 ≤ 1) ih) (unit x)
      rw [sub_add_cancel] at h₀
      have hc := Presentation.mul (i:=0) (j:=1) h₀ (letter x (Fin.last (d+1)))
      have hb := (level x 1).add_mem ih hc
      rw [pow_succ,clock,mul_add,mul_one,add_sub_right_comm]
      exact hb
  have hu (n : ℕ) : clock x ^ n ∈ level x 0 := by
    have h := (level x 0).add_mem (down x (by decide : 0 ≤ 1) (hp n)) (unit x)
    rwa [sub_add_cancel] at h
  have hv := letter x (idx d i)
  rw [orbit,← pow_mul]
  have h₁ := Presentation.mul (i:=1) (j:=1) (hp ((H-1)*(i/(d+1)))) hv
  have h₂ := Presentation.mul (i:=2) (j:=0) h₁ (hu (i/(d+1)))
  have h₃ := Presentation.mul (i:=1) (j:=1) hv (hp (i/(d+1)))
  have h₄ := (level x 2).add_mem h₂ h₃
  rw [sub_mul,one_mul,sub_mul,mul_sub,mul_one,sub_add_sub_cancel] at h₄
  exact h₄

private theorem one_two (x : ℕ → R) : qc x 1 2 = x 0 * x 0 := by
  have hp : pc x 1 = x 0 := pc_power x 0
  rw [qc_pos x 1 (by decide : 0 < 2),ite_eq_right (by decide),zero_add,resto,sum_range_succ,
    sum_range_succ,sum_range_zero,qc_zero,zero_mul,zero_add,zero_add,qc_diag x (by decide : 0 < 1)]
  exact congrArg₂ (· * ·) hp hp

theorem square_form (d L r s : ℕ) :
    equation d X (2^r) L s 0 2 - X (idx d (L+s)) * X (idx d (L+s)) ∈ level X 3 := by
  let x := X (I:=Fin (d+2))
  have g := orb_weight x (2^r)
  have h := (g.shifted s).scale_many (b:=2) (k:=1) (by decide) (by decide) 1 L
  rw [mul_one,one_two,show shiftLetters (shiftLetters (orbit (2^r) x) s) L 0 =
    orbit (2^r) x (L+s) by simp [shiftLetters]] at h
  have ht := orbit_first x (2^r) (L+s)
  have hy : orbit (2^r) x (L+s) ∈ level x 1 := g.letters (L+s)
  have he := (level x 3).add_mem (Presentation.mul (i:=2) (j:=1) ht hy)
    (Presentation.mul (i:=1) (j:=2) (letter x (idx d (L+s))) ht)
  rw [sub_mul,mul_sub,sub_add_sub_cancel] at he
  have hv := (level x 3).add_mem h he
  rw [sub_add_sub_cancel] at hv
  exact hv

theorem outer_form (d r s : ℕ) (h : label C L j m) (hj : 0 < j) :
    ∃ Y : Free (Fin (d+2)), Y ∈ level X (weight j m - 1) ∧
    equation d X (2^r) L s j m - (X (idx d (L+s))*Y - Y*X (idx d (L+s)))
      ∈ level X (weight j m + 1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hb : m%2=1 := h.elim (fun h => (hj.ne' h.1).elim) (fun h => h.2.1)
  obtain ⟨b,rfl⟩ : ∃ b, m=2*b+1 := ⟨m/2,by omega⟩
  let x := X (I:=Fin (d+2))
  let t := shiftLetters (orbit (2^r) x) s
  let y := shiftLetters t L
  let Y := qc y (2*2^a) (2*b)
  have g := (orb_weight x (2^r)).shifted s
  have gy : Weights (fun i => (level x i).toAddSubgroup) y := g.shifted L
  have hY : Y ∈ level x (ones b) := by
    have hh := (gy.both (2*b)).2 (2*2^a)
    rwa [doubling_ones] at hh
  rw [weight,ite_eq_right hj.ne',odd_ones,Nat.add_sub_cancel]
  refine ⟨Y,hY,?_⟩
  have h₁ := leading_scale g (by omega : 0 < 2*b+1) (2^(a+1)) L
  rw [odd_ones,← pow_add,pow_succ' 2 a] at h₁
  let : CharP (Free (Fin (d+2))) 2 :=
    charP_of_injective_algebraMap (algebraMap k (Free (Fin (d+2)))).injective 2
  have h₂ := odd_qc gy (2^a) b (by positivity)
  have h₃ := (level x (ones b+2)).add_mem h₁ h₂
  rw [sub_add_sub_cancel] at h₃
  have hd : y 0 - x (idx d (L+s)) ∈ level x 2 := by
    simpa only [y,t,shiftLetters,zero_add] using orbit_first x (2^r) (L+s)
  have hi := Presentation.mul hd hY
  rw [Nat.add_comm 2 (ones b)] at hi
  have hh := (level x (ones b+2)).sub_mem hi (Presentation.mul hY hd)
  rw [sub_mul,mul_sub,sub_sub_sub_comm] at hh
  have ht := (level x (ones b+2)).add_mem h₃ hh
  rw [sub_add_sub_cancel] at ht
  exact ht

end
end UnitDistance.Ihara.Wild
