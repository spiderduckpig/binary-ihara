module

public import UnitDistance.Ihara.High.FusionGauge
public import UnitDistance.BinaryTower.FusionPolynomial

@[expose] public section

/-! A polynomial bound on the quotient of the two series. For a
coefficient outside the divisibility range, differentiation at the
least set bit gains one filtration degree. -/
namespace UnitDistance.Ihara.High.Fusion
open UnitDistance.BinaryTower.Slope (Weights bit_mul)
open PowerSeries

export UnitDistance.BinaryTower.Slope.Fusion (small_support product_range extent)

set_option autoImplicit false
noncomputable section

variable {R : Type*} [Ring R] [CharP R 2]
    {W : ℕ → AddSubgroup R} {x y : ℕ → R} {C : Cut} {L : ℕ}

variable (h : separate x y) (hx : Anchors C x L) (hy : Anchors C y L)
    (gx : Weights W x) (gy : Weights W y) (hn : W (L+1) = ⊥)
    {N : ℕ} (h₁ : ∀ i, x (i+N) = x i) (h₂ : ∀ i, y (i+N) = y i)

include h hx hy gx gy hn h₁ h₂ in
theorem gauge_degree (h0 : W 0 = ⊤)
    (n : ℕ) : ∀ b, extent L n < b → coeff b (gauge L N x y).val ∈ W n := by
  induction n with
  | zero => intro b _; rw [h0]; exact AddSubgroup.mem_top _
  | succ n ih =>
    intro b hb
    by_cases hd : 2^(cutOff L+L) ∣ b
    · rw [gauge_high h hx hy gx gy hn h₁ h₂ (by omega) hd]
      exact AddSubgroup.zero_mem _
    have ht : 0 < b := by omega
    obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd ht.ne'
    have hk : k ≤ cutOff L+L := by
      by_contra! he
      exact hd (dvd_mul_of_dvd_left (pow_dvd_pow 2 he.le) m)
    have hu := Nat.mul_le_mul_left L (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    rw [extent,Nat.succ_mul] at hb
    exact gx.step (product_range h gx gy hn) ((weights gx gy N).flow_range hn)
      (gauge_eq L N x y) ih (by positivity : 0 < 2^k) ((bit_mul k m).mpr (Nat.odd_iff.mp hm))
      (by unfold extent; omega)

include h hx hy gx gy hn h₁ h₂ in
theorem gauge_polynomial (h0 : W 0 = ⊤) {b : ℕ} (hb : extent L (L+1) < b) :
    coeff b (gauge L N x y).val = 0 := by
  have he := gauge_degree h hx hy gx gy hn h₁ h₂ h0 _ _ hb
  rwa [hn,AddSubgroup.mem_bot] at he

end
end UnitDistance.Ihara.High.Fusion
