module

public import UnitDistance.Ihara.High.Fusion
public import UnitDistance.Ihara.High.Polynomial
public import UnitDistance.BinaryTower.FusionGauge

@[expose] public section

/-! The merged series and the product agree on all sufficiently divisible
weights, and their quotient has zero coefficients at positive multiples
of a fixed power of two. -/
namespace UnitDistance.Ihara.High.Fusion
open UnitDistance.BinaryTower (ones)
open UnitDistance.BinaryTower.Slope (Weights pc pc_coeff series carry)
open PowerSeries Finset

export UnitDistance.BinaryTower.Slope.Fusion
  (cutOff eventual_source gauge gauge_eq inverse_digits)

set_option autoImplicit false
noncomputable section

variable {R : Type*} [Ring R] [CharP R 2]
    {W : ℕ → AddSubgroup R} {x y : ℕ → R} {C : Cut} {L : ℕ}

variable (h : separate x y) (hx : Anchors C x L) (hy : Anchors C y L)
    (gx : Weights W x) (gy : Weights W y) (hn : W (L+1) = ⊥)
    {N : ℕ} (h₁ : ∀ i, x (i+N) = x i) (h₂ : ∀ i, y (i+N) = y i)

include h hx hy gx gy hn h₁ h₂ in
theorem merged_high {b : ℕ} (hd : 2^cutOff L ∣ b) :
    pc (merge L N x y) b = entry x y b := by
  have hs := (normalized_high h gx gy hn hx hy (L+1) b
    (dvd_trans (pow_dvd_pow 2 (show start L ≤ cutOff L by unfold cutOff; omega)) hd)).1
  rw [hn,AddSubgroup.mem_bot,sub_eq_zero] at hs
  rw [← hs]
  have ht := dvd_trans (pow_dvd_pow 2 (show L+L+L ≤ cutOff L by unfold cutOff; omega)) hd
  obtain ⟨m,rfl⟩ := ht
  rw [pow_add,mul_assoc,shift_pc (weights gx gy N) hn (dvd_mul_right _ _),
    shift_pc (preserves gx gy) hn (dvd_mul_right _ _),eventual_source gx gy hn h₁ h₂]

include h hx hy gx gy hn h₁ h₂ in
theorem gauge_high {b : ℕ} (hb : 0 < b) (hd : 2^(cutOff L+L) ∣ b) :
    coeff b (gauge L N x y).val = 0 := by
  let z := merge L N x y
  have gz : Weights W z := weights gx gy N
  have eq : (gauge L N x y).val - 1 =
      ((product x y).val - (series z).val) * (series z).inv := by
    rw [sub_mul,Units.val_inv]
    rfl
  have hv : coeff b ((gauge L N x y).val - 1) = 0 := by
    rw [eq,coeff_mul]
    apply sum_eq_zero
    intro p hp
    rw [map_sub,pc_coeff]
    by_cases ht : ones p.1 + ones p.2 ≤ L
    · have hd' := (carry (show 2^(cutOff L+L) ∣ p.1+p.2 from
        (mem_antidiagonal.mp hp).symm ▸ hd) ht).1
      change (entry x y p.1 - pc (merge L N x y) p.1) * _ = 0
      rw [merged_high h hx hy gx gy hn h₁ h₂ hd',sub_self,zero_mul]
    have he := gx.anti (by omega : L+1 ≤ ones p.1+ones p.2)
      (gx.mul ((W _).sub_mem (entry_digits gx gy p.1) (gz.both _).1)
        (inverse_digits gz p.2))
    rwa [hn,AddSubgroup.mem_bot] at he
  rwa [map_sub,coeff_one,ite_eq_right hb.ne',sub_zero] at hv

end
end UnitDistance.Ihara.High.Fusion
