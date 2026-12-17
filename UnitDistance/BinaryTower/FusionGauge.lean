module

public import UnitDistance.BinaryTower.Fusion
public import UnitDistance.BinaryTower.Polynomial

@[expose] public section

/-! The merged normalization agrees with a product on every sufficiently divisible coefficient. The difference of the two normalized solutions is measured by a gauge with finite support. -/
namespace UnitDistance.BinaryTower.Slope.Fusion
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open PowerSeries Finset Trace.Raw Weights
noncomputable section
variable {R : Type*} [Ring R] [CharP R 2]
    {W : ℕ → AddSubgroup R} {x y : ℕ → R} {C : Cut} {L : ℕ}

def cutOff (L : ℕ) := start L+(L+L)+L

variable (h : separate x y) (hx : Anchors C x L) (hy : Anchors C y L)
    (gx : Weights W x) (gy : Weights W y) (hn : W (L+1) = ⊥)
    {N : ℕ} (h₁ : ∀ i, x (i+N) = x i) (h₂ : ∀ i, y (i+N) = y i)

include gx gy hn h₁ h₂ in
theorem eventual_source :
    shiftLetters (merge L N x y) (L+L) = shiftLetters (source x y) (L+L) := by
  let D := (start L+(L+L))*N
  have ex : shiftLetters x D = x := funext fun i => repeat_period x h₁ i _
  have ey : shiftLetters y D = y := funext fun i => repeat_period y h₂ i _
  funext i
  change source x y (i+(L+L)+D) = source x y (i+(L+L))
  rw [shift_source gx gy hn (Nat.le_add_left _ _) D,ex,ey]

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

def gauge (L N : ℕ) (x y : ℕ → R) := product x y * (series (merge L N x y))⁻¹

omit [CharP R 2] in
theorem gauge_eq (L N : ℕ) (x y : ℕ → R) :
    (gauge L N x y).val * (series (merge L N x y)).val = (product x y).val := by
  rw [← Units.val_mul,gauge,inv_mul_cancel_right]

omit [CharP R 2] in
include gx in
theorem inverse_digits (b : ℕ) :
    coeff b (series x).inv ∈ W (ones b) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    have he := congrArg (coeff b) (series x).inv_val
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ,Nat.sub_self,pc_coeff,pc_zero,mul_one] at he
    have hs : (∑ i ∈ range b, coeff i (series x).inv * coeff (b-i) (series x).val)
        ∈ W (ones b) := by
      apply AddSubgroup.sum_mem
      intro i hi
      have hi' := mem_range.mp hi
      rw [pc_coeff]
      apply gx.anti _ (gx.mul (ih i hi') (gx.both _).1)
      simpa [Nat.add_sub_of_le hi'.le] using ones_add i (b-i)
    rw [eq_sub_iff_add_eq'.mpr he]
    apply AddSubgroup.sub_mem _ _ hs
    rw [coeff_one]
    split
    · next he => subst b; simpa [pc_zero] using (gx.both 0).1
    · exact AddSubgroup.zero_mem _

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

end UnitDistance.BinaryTower.Slope.Fusion
