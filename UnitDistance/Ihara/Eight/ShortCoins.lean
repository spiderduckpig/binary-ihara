module

public import UnitDistance.Ihara.Eight.Rows
public import UnitDistance.Ihara.Three.CoinSplit

@[expose] public section

/-!
# The two deficits in a short companion row

At a split, write the deficits as b-u and 3K-v. Both are positive.
The first is strictly larger than the next occupied bit. Each deficit
then forces a string of ones in the complementary low bits of the
corresponding coefficient. At the last delay the second string gets
one more digit, and at the following delay no split survives.
-/
namespace UnitDistance.Ihara.Eight
open UnitDistance.BinaryTower (ones)
open High (weight)
set_option autoImplicit false
set_option maxHeartbeats 480000

variable {S i k p b q u v : ℕ}

namespace ShortCoins

theorem cap_add (k a : ℕ) : weight k (2^k+a) = 1 + weight k a := by
  rw [weight, weight, Nat.add_div_left _ (by positivity), Nat.add_mod_left]
  omega

theorem cap_weight (k : ℕ) : weight k (2^k) = 1 := by
  rw [High.weight_small _ _ (by have := (by positivity : 0 < 2^k); omega)]
  exact UnitDistance.BinaryTower.Slope.ones_power k

/-- The cap K separates one full coin from the low binary part. -/
theorem right_weight (hv : v < 3*2^k) (h : 3*2^k-v < 2*2^k) :
    weight k v = 1 + ones (2*2^k-(3*2^k-v)) := by
  calc
    _ = weight k (2^k+(2*2^k-(3*2^k-v))) := congrArg (weight k) (by omega)
    _ = _ := by rw [cap_add, High.weight_small k _ (by omega)]

/-- At a larger top, the suffix of length k+1 is disjoint from b-2K.
At the diagonal both sides have the same capped decomposition. -/
theorem left_weight (hki : k ≤ i) (hb : 0 < b) (hd : k < i → 2^(k+1) ∣ b)
    (he : k = i → b = 3*2^i) (hu : u < b) (h : b-u < 2*2^k) :
    weight i u = weight i (b-2*2^k) + ones (2*2^k-(b-u)) := by
  rcases lt_or_eq_of_le hki with hlt | rfl
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ i from hlt)
    obtain ⟨m, hm⟩ := hd hlt
    cases m with
    | zero => simp [hm] at hb
    | succ m =>
      have he' : b = 2^(k+1)*m + 2*2^k := by rw [hm, Nat.mul_succ, pow_succ']
      have hu' : 2*2^k-(b-u) + 2^(k+1)*m = u := by omega
      have hs := Three.weight_split (k+1) j (2*2^k-(b-u)) m (by rw [pow_succ']; omega)
      rw [hu'] at hs
      rw [hj, show b-2*2^k = 2^(k+1)*m by omega, High.weight_scale, hs, Nat.add_comm]
  · have he' := he rfl
    subst b
    rw [show 3*2^k-2*2^k = 2^k by omega, cap_weight]
    exact right_weight hu h

theorem deficits (hs : 2*S < 2^(k-10))
    (hb : cut.a*2^i + cut.b*2^(k-p) + 2*S < cut.b*b)
    (hu : ¬ aboveCut S i u) (hv : ¬ aboveCut S k v) :
    u + 2^(k-p) < b ∧ v < 3*2^k := by
  unfold aboveCut at hu hv
  have hs' := hs.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le k 10))
  constructor
  · apply (Nat.mul_lt_mul_left cut.den).mp
    rw [Nat.mul_add]
    omega
  · apply (Nat.mul_lt_mul_left cut.den).mp
    have hh := Nat.mul_le_mul_right (2^k) cut.hi
    rw [Nat.succ_mul, Nat.mul_comm 3 cut.b, Nat.mul_assoc cut.b] at hh
    omega

theorem relation (q k b : ℕ) :
    b+3*2^k-2^(k+1-q) = b+2^k+(2*2^k-2^(k+1-q)) := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le (k+1) q)
  rw [pow_succ'] at h
  omega

end ShortCoins

variable (hki : k ≤ i) (hk : 10 ≤ k) (hs : 2*S < 2^(k-10))
    (hp : p ≤ 9) (hb : cut.a*2^i + cut.b*2^(k-p) + 2*S < cut.b*b)
    (hd : k < i → 2^(k+1) ∣ b) (he : k = i → b = 3*2^i)

include hki hk hs hp hb hd he

theorem short_coins (hq : q ≤ p) :
    ∀ u v, u+v = b+3*2^k-2^(k+1-q) → ¬ aboveCut S i u → ¬ aboveCut S k v →
      weight i (b-2*2^k)+3 + 2*q + (if q=p then 1 else 0) ≤
        weight i u + weight k v := by
  intro u v huv hu hv
  obtain ⟨hu', hv'⟩ := ShortCoins.deficits hs hb hu hv
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le (k+1) q)
  rw [pow_succ'] at hl
  have hpw : 0 < 2^(k-p) := by positivity
  have ht₀ : 0 < 2^(k+1-q) := by positivity
  have hsum : b-u+(3*2^k-v) = 2^(k+1-q) := by omega
  have ha : b-u < 2^(k+1-q) := by omega
  have hc : 3*2^k-v < 2^(k+1-q) := by omega
  rw [ShortCoins.left_weight hki (by omega) hd he (by omega) (ha.trans_le hl),
    ShortCoins.right_weight hv' (hc.trans_le hl)]
  have h₁ := Three.Operators.ones_short (Nat.sub_le (k+1) q) (by omega) ha
  by_cases heq : q = p
  · subst q
    rw [ite_eq_left rfl]
    have ht : 2^(k+1-p) = 2*2^(k-p) := by rw [show k+1-p = k-p+1 by omega, pow_succ']
    have h₂ := Three.Operators.ones_short (by omega : k-p ≤ k+1)
      (by omega) (show 3*2^k-v < 2^(k-p) by omega)
    omega
  · rw [ite_eq_right heq]
    have h₂ := Three.Operators.ones_short (Nat.sub_le (k+1) q) (by omega) hc
    omega

omit hki hk hs hp hb hd he in
theorem short_dead (_hki : k ≤ i) (_hk : 10 ≤ k) (hs : 2*S < 2^(k-10))
    (_hp : p ≤ 9) (hb : cut.a*2^i + cut.b*2^(k-p) + 2*S < cut.b*b)
    (_hd : k < i → 2^(k+1) ∣ b) (_he : k = i → b = 3*2^i) :
    ∀ u v, u+v = b+3*2^k-2^(k+1-(p+1)) → ¬ aboveCut S i u → ¬ aboveCut S k v → False := by
  intro u v huv hu hv
  obtain ⟨hu', hv'⟩ := ShortCoins.deficits hs hb hu hv
  rw [show k+1-(p+1) = k-p by omega] at huv
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le k p)
  omega

/-- The same bound written at the increment of the isolated row. -/
theorem short_coins' (hq : q ≤ p) :
    ∀ u v, u+v = b+2^k+(2*2^k-2^(k+1-q)) → ¬ aboveCut S i u → ¬ aboveCut S k v →
      weight i (b-2*2^k)+3 + 2*q + (if q=p then 1 else 0) ≤
        weight i u + weight k v := by
  rw [← ShortCoins.relation]
  exact short_coins hki hk hs hp hb hd he hq

theorem short_dead' :
    ∀ u v, u+v = b+2^k+(2*2^k-2^(k+1-(p+1))) → ¬ aboveCut S i u →
      ¬ aboveCut S k v → False := by
  rw [← ShortCoins.relation]
  exact short_dead hki hk hs hp hb hd he

end UnitDistance.Ihara.Eight
