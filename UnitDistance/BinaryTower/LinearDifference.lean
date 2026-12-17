module

public import UnitDistance.BinaryTower.SolutionUnit

@[expose] public section

/-! The difference of two solutions has the expected linear term in
the filtered algebra, independently of the chosen frame. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open PowerSeries Weights Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable {R : Type*} [Ring R] [CharP R 2] {I : Type*} [Fintype I] {M A : Type*} [Field M]
    [Ring A] [Algebra M A] (b : Frame I R) (ι : R →+* A)
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {N : ℕ} {f : ℕ → R →+ k}

theorem sees_zero (g : Weights W x) {l : R →+ k} (h : kills W l 2)
    (h₁ : ∀ i, l (x i) = 0) (n : ℕ) (hn : 0 < n) : l (pc x n) = 0 := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have he := first_step g h
    rw [h₁,map_zero,zero_mul,sub_eq_zero] at he
    have hu := congrArg (coeff n) he
    rw [scalar_inflate,scalar,coeff_mk,inflate,coeff_mk] at hu
    rw [hu]
    split
    · rw [pc_coeff]; exact ih _ (by omega) g.next (fun j => h₁ _) (by omega)
    · exact map_zero _

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K] [CharP M 2]
    (e : PowerSeries k →+* K) (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (v w : field F e x N →+* M)

theorem same_point (g : Weights W x) {l : R →+ k} (h : kills W l 2)
    (h₁ : ∀ i, l (x i) = 0) :
    point e hN hx v 0 l = point e hN hx w 0 l := by
  have he : scalar x l = PowerSeries.C (l 1) := by
    ext n
    rw [scalar,coeff_mk,coeff_C]
    split
    · subst n; rw [pc_zero]
    · exact sees_zero g h h₁ n (by omega)
  have hu : coord F e hN hx l = if l 1 = 1 then 1 else 0 := by
    apply Subtype.ext
    change e (scalar x l) = _
    rcases binary (l 1) with ha|ha <;> simp [he,ha]
  rw [point_zero,point_zero,hu]
  split <;> simp

include hN hx in
theorem split_dual (h : Dual W x N f) {l : R →+ k} (hl : kills W l 2) :
    let a := l - ∑ i : Fin N, if l (x i.val) = 1 then f i.val else 0
    kills W a 2 ∧ ∀ j, a (x j) = 0 := by
  constructor
  · intro z hz
    rw [AddMonoidHom.sub_apply,hl z hz,AddMonoidHom.finsetSum_apply,sum_eq_zero,sub_zero]
    intro i _
    split
    · exact h.kills i.val i.isLt _ hz
    · rfl
  · intro j
    let u : Fin N := ⟨j%N,Nat.mod_lt j hN⟩
    have hu : x u.val = x j := by simpa [u,shiftLetters] using congrFun (shift_mod hN hx j) 0
    rw [AddMonoidHom.sub_apply,AddMonoidHom.finsetSum_apply,sum_eq_single u,hu]
    · rcases binary (l (x j)) with hh|hh <;> simp [hh,h.letters u.val u.isLt,u]
    · intro i _ hi
      have he : j%N ≠ i.val := fun he => hi (Fin.ext he.symm)
      split
      · rw [h.letters i.val i.isLt,ite_eq_right he]
      · rfl
    · simp

theorem difference (g : Weights W x) (h : Dual W x N f) :
    let q := point e hN hx w 0 - point e hN hx v 0
    solution b ι e hN hx w 0 - solution b ι e hN hx v 0 -
      ∑ i : Fin N, q (f i.val) • ι (x i.val) ∈ extSpace M ι (W 2) := by
  intro q
  have he : ∀ l : R →+ k, kills W l 2 →
      (q - ∑ i : Fin N, atom (x i.val) (q (f i.val))) l = 0 := by
    intro l hl
    obtain ⟨ha,hu⟩ := split_dual hN hx h hl
    have hh := same_point e hN hx w v g ha hu
    have ht : q (l - ∑ i : Fin N, if l (x i.val) = 1 then f i.val else 0) = 0 :=
      sub_eq_zero.mpr hh
    rw [map_sub,map_sum,sub_eq_zero] at ht
    rw [AddMonoidHom.sub_apply,sub_eq_zero,AddMonoidHom.finsetSum_apply,ht]
    apply sum_congr rfl
    intro i _
    rw [atom_apply]; split <;> simp
  have hh := pack_mem b ι (W 2) _ he
  rw [map_sub,map_sum] at hh
  simp only [pack_atom] at hh
  unfold q at hh ⊢
  rw [map_sub] at hh
  exact hh

end
end UnitDistance.BinaryTower.Slope.Coordinates
