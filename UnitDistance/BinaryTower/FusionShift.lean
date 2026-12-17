module

public import UnitDistance.BinaryTower.FusionDigits

@[expose] public section

/-! The new letter defined by the coefficient of a large power of two
commutes exactly with shifts. This includes periodicity and conjugation. -/
namespace UnitDistance.BinaryTower.Slope.Fusion
open PowerSeries Finset Trace.Raw Weights
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
variable {R : Type*} [Ring R] [CharP R 2]
    {W : ℕ → AddSubgroup R} {x y : ℕ → R} {C : Cut} {L : ℕ}

variable (gx : Weights W x) (gy : Weights W y) (hn : W (L+1) = ⊥)
omit [CharP R 2] in
include gx hn in
theorem shift_pc {b : ℕ} (hd : 2^L ∣ b) (j : ℕ) :
    pc x (2^j*b) = pc (shiftLetters x j) b := by
  by_cases hb : b = 0
  · simp [hb,pc_zero]
  have hp := Nat.pos_of_ne_zero hb
  have h := gx.anti (show L+1 ≤ L+2 by omega) (gx.scale_many hp hd b j)
  rwa [qc_diag x (by positivity),qc_diag _ hp,hn,AddSubgroup.mem_bot,sub_eq_zero] at h

include gx gy hn in
theorem shift_source {n : ℕ} (hn' : L+L ≤ n) (j : ℕ) :
    source x y (n+j) = source (shiftLetters x j) (shiftLetters y j) n := by
  let I := antidiagonal (2^n : ℕ)
  let J := antidiagonal (2^(n+j) : ℕ)
  let f := fun p : ℕ × ℕ => (2^j*p.1,2^j*p.2)
  let A := fun p : ℕ × ℕ => pc x p.1 * pc y p.2
  have inj : Function.Injective f := by
    intro u v he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^j)
      (congrArg Prod.fst he)) (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^j)
      (congrArg Prod.snd he))
  have hsub : I.image f ⊆ J := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    apply mem_antidiagonal.mpr
    change 2^j*q.1+2^j*q.2=2^(n+j)
    rw [← mul_add,mem_antidiagonal.mp hq,← pow_add,add_comm j]
  have vanish (p : ℕ × ℕ) (hp : p ∈ J) (hi : p ∉ I.image f) : A p = 0 := by
    have he := mem_antidiagonal.mp hp
    by_cases ht : ones p.1 + ones p.2 ≤ L
    · have hd : 2^(j+L) ∣ p.1+p.2 := by
        rw [he]
        exact pow_dvd_pow 2 (by omega)
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := carry hd ht
      exfalso
      apply hi
      refine mem_image.mpr ⟨(a,b),mem_antidiagonal.mpr ?_,Prod.ext ha.symm hb.symm⟩
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^j)
      change 2^j*(a+b) = 2^j*2^n
      rw [mul_add,← ha,← hb,he,← pow_add,add_comm j]
    have h := gx.anti (by omega : L+1 ≤ ones p.1+ones p.2)
      (gx.mul (gx.both p.1).1 (gy.both p.2).1)
    rw [hn,AddSubgroup.mem_bot] at h
    exact h
  rw [source,source,entry_sum,entry_sum]
  change ∑ p ∈ J, A p = _
  rw [← sum_subset hsub vanish,sum_image inj.injOn]
  apply sum_congr rfl
  intro p hp
  by_cases ht : ones p.1 + ones p.2 ≤ L
  · have hd : 2^(L+L) ∣ p.1+p.2 := by
      rw [mem_antidiagonal.mp hp]
      exact pow_dvd_pow 2 hn'
    obtain ⟨h₁,h₂⟩ := carry hd ht
    exact congrArg₂ (· * ·) (shift_pc gx hn h₁ j) (shift_pc gy hn h₂ j)
  have hx := gx.mul (gx.both (2^j*p.1)).1 (gy.both (2^j*p.2)).1
  rw [times_power_ones,times_power_ones] at hx
  have hy := gx.mul ((gx.shifted j).both p.1).1 ((gy.shifted j).both p.2).1
  have hz := gx.anti (by omega : L+1 ≤ ones p.1+ones p.2) ((W _).sub_mem hx hy)
  rw [hn,AddSubgroup.mem_bot,sub_eq_zero] at hz
  exact hz

theorem map_source {S : Type*} [Ring S] [CharP S 2] (σ : R →+* S) (x y : ℕ → R) (n : ℕ) :
    σ (source x y n) = source (σ ∘ x) (σ ∘ y) n := by
  simp only [source,entry_sum,map_sum,map_mul,map_pc]

include gx gy hn in
theorem transport {n j : ℕ} (hn' : L+L ≤ n) (σ : R →+* R)
    (hx : ∀ i, x (i+j) = σ (x i)) (hy : ∀ i, y (i+j) = σ (y i)) :
    source x y (n+j) = σ (source x y n) := by
  rw [shift_source gx gy hn hn',map_source,show shiftLetters x j = σ ∘ x from funext hx,
    show shiftLetters y j = σ ∘ y from funext hy]

end
end UnitDistance.BinaryTower.Slope.Fusion
