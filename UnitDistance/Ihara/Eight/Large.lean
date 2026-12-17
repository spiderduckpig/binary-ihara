module

public import UnitDistance.Ihara.Eight.Rows

@[expose] public section

/-!
# Exact labels at sufficiently large top indices

An approximation from above to a rational with odd denominator has
many binary digits. Once the error is smaller than a block, an empty
block at least as wide as the denominator would force exact divisibility.
We use blocks of fifteen digits. The capped binary weight thus
bounds the distance between the top exponent and the lowest set bit.
-/
namespace UnitDistance.Ihara.Eight
open UnitDistance.BinaryTower (ones ones_block)
open UnitDistance.BinaryTower.Slope (ones_pos)
set_option autoImplicit false
set_option maxHeartbeats 550000

/-- Minimum sufficient top exponent for slack S, cutoff L and desired
lower index N. -/
def large (S L N : ℕ) : ℕ :=
  Nat.clog 2 (cut.a+2*S+1) + 15*L + max N (Nat.clog 2 (2*S+1))

variable {S L N i j k m : ℕ}

namespace Large

theorem not_dvd (j : ℕ) : ¬ cut.b ∣ cut.a*2^j := by
  have hc : Nat.Coprime cut.b (2^j) :=
    Nat.Coprime.pow_right j (by decide +kernel)
  intro h
  exact (by decide +kernel : ¬ cut.b ∣ cut.a) (hc.dvd_of_dvd_mul_right h)

/-- In a fifteen-bit interval with the error below it and the top above
it, at least one digit of m is set. -/
theorem block {s q : ℕ} (he : cut.b*m = cut.a*2^j + s)
    (hs : s < 2^q) (hj : q+15 ≤ j) : 2^q ≤ m % 2^(q+15) := by
  by_contra! h
  have hr : cut.b*(m % 2^(q+15)) < 2^(q+15) := by
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h cut.den) ?_
    rw [pow_add, Nat.mul_comm cut.b]
    exact Nat.mul_le_mul_left _ (by decide +kernel)
  have hd : 2^(q+15) ∣ cut.a*2^j := dvd_mul_of_dvd_right (pow_dvd_pow 2 hj) _
  have hs' : s < 2^(q+15) :=
    hs.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hm : cut.b*(m % 2^(q+15)) = s := by
    calc
      _ = (cut.b*m) % 2^(q+15) := by
        rw [← Nat.mul_mod_mod, Nat.mod_eq_of_lt hr]
      _ = s := by
        rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt hs']
  exact not_dvd j (by
    have h₁ : cut.b ∣ cut.a*2^j + s := he ▸ dvd_mul_right cut.b m
    have h₂ : cut.b ∣ s := hm ▸ dvd_mul_right cut.b _
    simpa only [Nat.add_sub_cancel] using Nat.dvd_sub h₁ h₂)

theorem digits {a b : ℕ} (m : ℕ) (h : a ≤ b) :
    ones (m % 2^b) = ones (m % 2^a) + ones ((m % 2^b) / 2^a) := by
  have he := ones_block a ((m % 2^b) % 2^a) ((m % 2^b) / 2^a)
    (Nat.mod_lt _ (by positivity))
  rw [Nat.mod_add_div, Nat.mod_mod_of_dvd m (pow_dvd_pow 2 h)] at he
  exact he

theorem count {s H : ℕ} (he : cut.b*m = cut.a*2^j + s)
    (hs : s < 2^H) (n : ℕ) (hn : H+15*n ≤ j) :
    n ≤ ones (m % 2^(H+15*n)) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at hn ⊢
    have hh := ih (by omega)
    have hl : s < 2^(H+15*n) :=
      hs.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    have hm := block he hl hn
    have hu := ones_pos (Nat.div_pos hm (by positivity))
    rw [digits m (Nat.le_add_right (H+15*n) 15)]
    omega

theorem distance (ha : cut.a*2^j < cut.b*m) (hb : cut.b*m ≤ cut.a*2^j + (cut.a+2*S))
    (hw : High.weight j m ≤ L) :
    j < Nat.clog 2 (cut.a+2*S+1) + 15*L := by
  by_contra! hj
  let H := Nat.clog 2 (cut.a+2*S+1)
  let s := cut.b*m - cut.a*2^j
  have he : cut.b*m = cut.a*2^j + s := (Nat.add_sub_of_le ha.le).symm
  have hs : s < 2^H := lt_of_lt_of_le (by unfold s; omega)
    (Nat.le_pow_clog (by decide : 1 < 2) (cut.a+2*S+1))
  have hl := count he hs L hj
  unfold H at hl
  have hm : 2^j ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ cut.den
    exact (Nat.mul_le_mul_right _ (show cut.b ≤ cut.a by decide +kernel)).trans ha.le
  have hu := Nat.div_pos hm (by positivity)
  rw [High.weight, digits m hj] at hw
  omega

end Large

/-- The slack becomes immaterial after dividing by a sufficiently large
power of two. No parity restriction is needed for these inequalities. -/
theorem large_bounds (hi : large S L N ≤ i) (hik : i = j+k)
    (ha : aboveCut S i (m*2^k)) (hb : cut.b*(m*2^k) ≤ cut.a*(2^i+2^k) + 2*S)
    (hw : High.weight j m ≤ L) :
    N ≤ k ∧ 2*S < 2^k ∧ cut.a*2^j < cut.b*m ∧ cut.b*m ≤ cut.a*(2^j+1) := by
  have hk : 0 < 2^k := by positivity
  have ha' : cut.a*2^j*2^k + S < cut.b*m*2^k := by
    simpa only [aboveCut, hik, pow_add, ← Nat.mul_assoc] using ha
  have hb' : cut.b*m*2^k ≤ (cut.a*2^j+cut.a)*2^k + 2*S := by
    simpa only [hik, pow_add, Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc] using hb
  have hlo : cut.a*2^j < cut.b*m := (Nat.mul_lt_mul_right hk).mp (by omega)
  have hu : cut.b*m ≤ cut.a*2^j + (cut.a+2*S) := by
    apply Nat.le_of_mul_le_mul_right _ hk
    rw [← Nat.add_assoc, Nat.add_mul]
    have := Nat.le_mul_of_pos_right (2*S) hk
    omega
  have hj := Large.distance hlo hu hw
  unfold large at hi
  have hs : 2*S < 2^k := by
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega : Nat.clog 2 (2*S+1) ≤ k)
  refine ⟨by omega, hs, hlo, ?_⟩
  by_contra! h
  have he := Nat.mul_le_mul_right (2^k) (show cut.a*(2^j+1)+1 ≤ cut.b*m from h)
  rw [Nat.mul_add cut.a, Nat.mul_one, Nat.add_mul, Nat.one_mul] at he
  omega

theorem large_label (hi : large S L N ≤ i) (hik : i = j+k)
    (hj : 0 < j) (ho : m%2 = 1)
    (ha : aboveCut S i (m*2^k)) (hb : cut.b*(m*2^k) ≤ cut.a*(2^i+2^k) + 2*S)
    (hw : High.weight j m ≤ L) :
    N ≤ k ∧ High.label cut L j m := by
  obtain ⟨hn, _, h₁, h₂⟩ := large_bounds hi hik ha hb hw
  exact ⟨hn, .inr ⟨hj, ho, h₁, h₂, hw⟩⟩

theorem large_companion (hi : large S L (10 + Nat.clog 2 (2*S+1)) ≤ i) (hik : i = j+k)
    (hj : 0 < j) (ho : m%2 = 1)
    (ha : aboveCut S i (m*2^k)) (hb : cut.b*(m*2^k) ≤ cut.a*(2^i+2^k) + 2*S)
    (hw : High.weight j m ≤ L) :
    10 ≤ k ∧ 2*S < 2^(k-10) ∧ High.label cut L j m := by
  obtain ⟨hn, hh⟩ := large_label hi hik hj ho ha hb hw
  exact ⟨by omega, (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
    (by omega : Nat.clog 2 (2*S+1) ≤ k-10), hh⟩

/-- Version with the actual weight at the given top. -/
theorem large_scaled (hi : large S L N ≤ i) (hik : i = j+k)
    (hj : 0 < j) (ho : m%2 = 1)
    (ha : aboveCut S i (m*2^k)) (hb : cut.b*(m*2^k) ≤ cut.a*(2^i+2^k) + 2*S)
    (hw : High.weight i (m*2^k) ≤ L) :
    N ≤ k ∧ High.label cut L j m := by
  rw [hik, Nat.add_comm, Nat.mul_comm, High.weight_scale] at hw
  exact large_label hi hik hj ho ha hb hw

/-- At equal exponents the sole admissible even multiplier is four. -/
theorem large_even (hi : large S L N ≤ i) (ho : m%2 = 0)
    (ha : aboveCut S i (m*2^i)) (hb : cut.b*(m*2^i) ≤ cut.a*(2^i+2^i) + 2*S)
    (hw : High.weight i (m*2^i) ≤ L) :
    N ≤ i ∧ m = 4 := by
  have hh : High.weight 0 m ≤ L := by
    rw [← High.weight_scale i 0 m, Nat.add_zero, Nat.mul_comm]
    exact hw
  obtain ⟨hn, _, h₁, h₂⟩ := large_bounds hi (Nat.zero_add i).symm ha hb hh
  rw [pow_zero] at h₁ h₂
  rw [Nat.mul_one] at h₁
  have h₃ : 2 < m := (Nat.mul_lt_mul_left cut.den).mp (by
    rw [Nat.mul_comm cut.b]
    exact cut.lo.trans h₁)
  have h₄ : m < 6 := (Nat.mul_lt_mul_left cut.den).mp (by
    refine h₂.trans_lt ?_
    exact (Nat.mul_lt_mul_of_pos_right cut.hi (by decide : 0 < 1+1)).trans_eq (by ring))
  exact ⟨hn, by omega⟩

end UnitDistance.Ihara.Eight
