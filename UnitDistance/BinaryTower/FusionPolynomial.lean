module

public import UnitDistance.BinaryTower.FusionGauge

@[expose] public section

/-! Fusion preserves the product up to a polynomial over the original coefficient ring. This makes the two cocycles identical after substituting any Galois-fixed parameter. -/
namespace UnitDistance.BinaryTower.Slope.Fusion
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open PowerSeries Finset Trace.Raw Weights
noncomputable section
variable {R : Type*} [Ring R] [CharP R 2]
    {W : ℕ → AddSubgroup R} {x y : ℕ → R} {C : Cut} {L : ℕ}

variable (h : separate x y) (hx : Anchors C x L) (hy : Anchors C y L)
    (gx : Weights W x) (gy : Weights W y) (hn : W (L+1) = ⊥)
    {N : ℕ} (h₁ : ∀ i, x (i+N) = x i) (h₂ : ∀ i, y (i+N) = y i)

include gx hn in
theorem small_support {a b : ℕ} (ha : L*a < b) :
    value (series x) a b = 0 := by
  by_cases hp : 0 < a
  · exact (gx.flow_range hn a b hp).2 ha
  have hb : b ≠ 0 := by omega
  rw [show a=0 by omega,value,flow_zero,coeff_one,ite_eq_right hb]

include h gx gy hn in
theorem product_range : FlowRange (product x y) W L := by
  intro a b ha
  rw [value_product h]
  constructor
  · apply AddSubgroup.sum_mem
    intro ij hij
    apply AddSubgroup.sum_mem
    intro pq hpq
    have he := mem_antidiagonal.mp hij
    by_cases hi : 0 < ij.1
    · exact gx.anti (Nat.le_add_right _ _)
        (gx.mul (gx.flow_range hn _ _ hi).1 (gy.digits ij.2 pq.2))
    have hj : 0 < ij.2 := by omega
    exact gx.anti (Nat.le_add_left _ _)
      (gx.mul (gx.digits ij.1 pq.1) (gy.flow_range hn _ _ hj).1)
  intro hb
  apply sum_eq_zero
  intro ij hij
  apply sum_eq_zero
  intro pq hpq
  rw [← mem_antidiagonal.mp hij,← mem_antidiagonal.mp hpq,mul_add] at hb
  by_cases hi : L*ij.1 < pq.1
  · rw [small_support gx hn hi,zero_mul]
  rw [small_support gy hn (show L*ij.2 < pq.2 by omega),mul_zero]

def extent (L n : ℕ) := n * (L*2^(cutOff L+L))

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

end UnitDistance.BinaryTower.Slope.Fusion
