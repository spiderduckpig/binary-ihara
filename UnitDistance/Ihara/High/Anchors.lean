module

public import UnitDistance.Ihara.High.AnchorData
public import UnitDistance.Ihara.High.PoleOrder
public import UnitDistance.Ihara.Ranks.Top

@[expose] public section

/-!
# Pole control from the fourth and retained odd equations

Divisibility by 2^(L+2) ensures that even the fourth equation can be
transported from scale L. For an odd numerator the same divisibility
allows transport before applying the capped binary weight estimate.
-/
namespace UnitDistance.Ihara.High
open UnitDistance.BinaryTower.Slope (Weights value series normalized qc_value low_mul)
open UnitDistance.BinaryTower.Trace.Raw (low)
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

variable {R : Type*} [Ring R] [CharP R 2] {W : ℕ → AddSubgroup R} {x : ℕ → R}
    {C : Cut} {L : ℕ}

theorem Anchors.window (h : Anchors C x L) (g : Weights W x)
    (hn : W (L+1) = ⊥) : Window C (series x) W (L+2) L where
  nil := hn
  anti := g.anti
  mul := g.mul
  aug := fun a b ha => by rw [qc_value x ha]; exact g.aug _ _
  digits := g.digits
  finite := g.finite hn
  eqs := by
    intro b hd
    constructor
    · rintro k m rfl hm ht
      have he : 2^k*m ≠ low (2^k*m) := by
        rw [low_mul k ht]
        exact (lt_mul_of_one_lt_right (by positivity : 0 < 2^k) (by omega : 1 < m)).ne'
      have hp : 0 < m := by omega
      have ho := normalized x (b:=2^k*m) (by positivity) he
      rwa [low_mul k ht] at ho
    · rintro i rfl
      change 2^(L+2) ∣ 2^i*4 at hd
      have hl := Nat.le_of_dvd (by positivity) hd
      rw [show 2^i*4 = 2^(i+2) by rw [pow_add]; rfl] at hl
      have hu : L ≤ i := by
        by_contra! hh
        exact hl.not_gt (Nat.pow_lt_pow_right (by decide) (by omega : i+2 < L+2))
      exact (g.adapt hn hu 0 (by decide : 0 < 4)).trans (h.fourth _)
    · rintro k j m rfl hj hm h₁ h₂
      have hk : L ≤ k := by
        by_contra! he
        have hc : 2^(k+1) ∣ 2^k*m := dvd_trans (pow_dvd_pow 2 (by omega)) hd
        rw [pow_succ] at hc
        have hx := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^k) hc
        omega
      rw [g.adapt hn hk j (by omega : 0 < m)]
      by_cases ht : weight j m ≤ L
      · exact h.sparse _ j m hj hm h₁ h₂ ht
      have hu := g.anti (by omega : L+1 ≤ weight j m) (scale_depth g (k-L) L j m)
      rwa [hn,AddSubgroup.mem_bot] at hu

theorem Anchors.pole_bound (h : Anchors C x L) (g : Weights W x) (hn : W (L+1) = ⊥)
    {a b : ℕ} (hb : C.a*a+slack C (L+2) L L < C.b*b) :
    value (series x) a b = 0 := (h.window g hn).pole_bound hb

end
end UnitDistance.Ihara.High
