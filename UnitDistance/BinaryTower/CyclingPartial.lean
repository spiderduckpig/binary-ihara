module

public import UnitDistance.BinaryTower.Ratio

@[expose] public section

/-! Versions of FirstPeriod and LinearDifference in which the tangent period
is a divisor of the full period. Only the linear observations need repeat. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open PowerSeries Weights Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable {R : Type*} [Ring R] [CharP R 2] {I : Type*} [Fintype I] {M A : Type*} [Field M]
    [Ring A] [Algebra M A] (b : Frame I R) (ι : R →+* A)
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {N : ℕ} {f : ℕ → R →+ k}


theorem short_period {N : ℕ} {l : R →+ k} (g : Weights W x) (h : kills W l 2)
    (hc : ∀ j < N, l (x j) = if j=0 then 1 else 0) (hN : 0 < N)
    (hx : ∀ j, l (x (j+N)) = l (x j)) :
    scalar x l - (scalar x l)^(2^N) = X := by
  let a (i : ℕ) := scalar (shiftLetters x i) l
  have step (i : ℕ) (hi : i < N) : a i - a (i+1)^2 = if i=0 then X else 0 := by
    have he := first_step (g.shifted i) h
    have ht : advance (shiftLetters x i) = shiftLetters x (i+1) := by
      funext j; simp only [advance,shiftLetters]; congr 1; omega
    rw [ht,show shiftLetters x i 0=x i by simp [shiftLetters],hc i hi] at he
    unfold a
    split <;> rename_i hi0 <;> simpa only [hi0,↓reduceIte,map_zero,map_one,
      one_mul,zero_mul] using he
  have ht (j : ℕ) (hj : j+1 ≤ N) : a 0 - a (j+1)^(2^(j+1)) = X := by
    induction j with
    | zero => simpa using step 0 hN
    | succ j ih =>
      have hh := step (j+1) hj
      rw [ite_eq_right (by omega : j+1 ≠ 0),sub_eq_zero] at hh
      have hu := ih (by omega)
      rw [hh,← pow_mul,← pow_succ'] at hu
      exact hu
  have hh := ht (N-1) (by omega)
  rw [Nat.sub_add_cancel hN] at hh
  have ha : a N = scalar x l := same_scalar (g.shifted N) g h h rfl hx
  rw [ha] at hh
  exact hh

omit [CharP R 2] in
theorem split_short {m : ℕ} (hm : 0 < m) (h : Dual W x m f) {l : R →+ k} (hl : kills W l 2)
    (ht : ∀ i, l (x (i%m)) = l (x i)) :
    let a := l - ∑ i : Fin m, if l (x i.val) = 1 then f i.val else 0
    kills W a 2 ∧ ∀ j, a (x j) = 0 := by
  constructor
  · intro z hz
    rw [AddMonoidHom.sub_apply,hl z hz,AddMonoidHom.finsetSum_apply,sum_eq_zero,sub_zero]
    intro i _
    split
    · exact h.kills i.val i.isLt _ hz
    · rfl
  · intro j
    let u : Fin m := ⟨j%m,Nat.mod_lt j hm⟩
    have hu : l (x u.val) = l (x j) := ht j
    rw [AddMonoidHom.sub_apply,AddMonoidHom.finsetSum_apply,sum_eq_single u,hu]
    · rcases binary (l (x j)) with hh|hh <;> simp [hh,h.letters u.val u.isLt,u]
    · intro i _ hi
      have he : j%m ≠ i.val := fun he => hi (Fin.ext he.symm)
      split
      · rw [h.letters i.val i.isLt,ite_eq_right he]
      · rfl
    · simp

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K] [CharP M 2]
    (e : PowerSeries k →+* K) (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (v w : field F e x N →+* M)

theorem difference_short {m : ℕ} (g : Weights W x) (h : Dual W x m f) (hm : 0 < m)
    (ht : ∀ l : R →+ k, kills W l 2 → ∀ i, l (x (i%m)) = l (x i)) :
    let q := point e hN hx w 0 - point e hN hx v 0
    solution b ι e hN hx w 0 - solution b ι e hN hx v 0 -
      ∑ i : Fin m, q (f i.val) • ι (x i.val) ∈ extSpace M ι (W 2) := by
  intro q
  have he : ∀ l : R →+ k, kills W l 2 →
      (q - ∑ i : Fin m, atom (x i.val) (q (f i.val))) l = 0 := by
    intro l hl
    obtain ⟨ha,hu⟩ := split_short hm h hl (ht l hl)
    have hh := same_point e hN hx w v g ha hu
    have ht : q (l - ∑ i : Fin m, if l (x i.val) = 1 then f i.val else 0) = 0 :=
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
