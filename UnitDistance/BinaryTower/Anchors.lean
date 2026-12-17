module

public import UnitDistance.BinaryTower.Scale

@[expose] public section

/-! Derive the pole bound on the normalized series from the translated
square and sparse equations at a single scale. Only labels with at most
L bits need to be imposed in a quotient with W(L+1)=0. -/
namespace UnitDistance.BinaryTower.Slope
open Trace.Raw Weights
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

variable {R : Type*} [Ring R] [CharP R 2] {W : ℕ → AddSubgroup R} {x : ℕ → R}
    {C : Cut} {L : ℕ}

def atScale (x : ℕ → R) (L j m : ℕ) := qc x (2^(L+j)) (2^L*m)

structure Anchors (C : Cut) (x : ℕ → R) (L : ℕ) : Prop where
  square : ∀ i, atScale (shiftLetters x i) L 0 2 = 0
  sparse : ∀ i j m, 0 < j → m%2=1 → C.a*2^j < C.b*m → C.b*m ≤ C.a*(2^j+1) →
    ones m ≤ L → atScale (shiftLetters x i) L j m = 0

theorem times_power_ones (k m : ℕ) : ones (2^k*m) = ones m := by
  have hh := ones_block k 0 m (by positivity)
  simpa only [zero_add,show ones 0=0 by decide +kernel] using hh

theorem Weights.adapt (g : Weights W x) (hn : W (L+1) = ⊥)
    {k : ℕ} (hk : L ≤ k) (j : ℕ) {m : ℕ} (hm : 0 < m) :
    value (series x) (2^(k+j)) (2^k*m) = atScale (shiftLetters x (k-L)) L j m := by
  have hd : 2^L ∣ 2^L*m := dvd_mul_right _ _
  have ha := g.anti (show L+1 ≤ L+2 by omega)
    (g.scale_many (by positivity) hd (2^(L+j)) (k-L))
  rw [hn,AddSubgroup.mem_bot,sub_eq_zero,← pow_add,← mul_assoc,← pow_add,
    ← Nat.add_assoc,Nat.sub_add_cancel hk] at ha
  rw [qc_value x (by positivity)]
  exact ha

theorem Anchors.window (h : Anchors C x L) (g : Weights W x)
    (hn : W (L+1) = ⊥) : Window C (series x) W (L+1) L where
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
      change 2^(L+1) ∣ 2^i*2 at hd
      have hl := Nat.le_of_dvd (by positivity) hd
      rw [← pow_succ] at hl
      have hu : L ≤ i := by
        by_contra! hh
        exact hl.not_gt (Nat.pow_lt_pow_right (by decide) (by omega : i+1 < L+1))
      exact (g.adapt hn hu 0 (by decide : 0 < 2)).trans (h.square _)
    · rintro k j m rfl hj hm h₁ h₂
      by_cases ht : ones m ≤ L
      · have hk : L ≤ k := by
          by_contra! he
          have hc : 2^(k+1) ∣ 2^k*m := dvd_trans (pow_dvd_pow 2 (by omega)) hd
          rw [pow_succ] at hc
          have hx := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^k) hc
          omega
        exact (g.adapt hn hk j (by omega : 0 < m)).trans (h.sparse _ j m hj hm h₁ h₂ ht)
      have he := g.digits (2^(k+j)) (2^k*m)
      rw [times_power_ones] at he
      have hu := g.anti (by omega : L+1 ≤ ones m) he
      rwa [hn,AddSubgroup.mem_bot] at hu

theorem Anchors.pole_bound (h : Anchors C x L) (g : Weights W x) (hn : W (L+1) = ⊥)
    {a b : ℕ} (hb : C.a*a+slack C (L+1) L L < C.b*b) :
    value (series x) a b = 0 := (h.window g hn).pole_bound hb

end
end UnitDistance.BinaryTower.Slope
