module

public import UnitDistance.Ihara.Eight.ShortCoins

@[expose] public section

/-!
# The second coefficient at a zero gap

At increment K/2 the excess of the first deficit over K and the
second deficit are positive and sum to K/2. Each complementary
binary suffix therefore needs one more digit. Together with the
unaffected upper digits these pay for three degrees beyond the
nominal row shift.
-/
namespace UnitDistance.Ihara.Eight
open UnitDistance.BinaryTower (ones)
set_option autoImplicit false
set_option maxHeartbeats 470000

theorem second_coins {S i k b : ℕ} (hki : k ≤ i) (hk : 10 ≤ k)
    (hs : 2*S < 2^(k-10)) (hb : cut.a*2^i + cut.b*2^k + 2*S < cut.b*b)
    (hd : k < i → 2^(k+1) ∣ b) (he : k = i → b = 3*2^i) :
    ∀ u v, u+v = b+2^k+2^(k-1) → ¬ aboveCut S i u → ¬ aboveCut S k v →
      High.weight i (b-2*2^k)+3 + 3 ≤ High.weight i u + High.weight k v := by
  intro u v huv hu hv
  obtain ⟨hu',hv'⟩ := ShortCoins.deficits (p:=0) hs hb hu hv
  rw [Nat.sub_zero] at hu'
  have he' : 2^k = 2*2^(k-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have h₁ : b-u-2^k < 2^(k-1) := by omega
  have h₂ : 3*2^k-v < 2^(k-1) := by omega
  rw [ShortCoins.left_weight (u:=u) hki (by omega) hd he (by omega) (by omega),
    ShortCoins.right_weight (v:=v) hv' (by omega)]
  have hleft := Three.Operators.ones_short (by omega : k-1 ≤ k-1+1) (by omega) h₁
  have hright := Three.Operators.ones_short (by omega : k-1 ≤ k+1) (by omega) h₂
  rw [show 2*2^(k-1)-(b-u-2^k) = 2*2^k-(b-u) by omega] at hleft
  omega

end UnitDistance.Ihara.Eight
