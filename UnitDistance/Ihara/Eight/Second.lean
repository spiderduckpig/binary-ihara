module

public import UnitDistance.Ihara.Eight.SecondPower
public import UnitDistance.Ihara.Eight.SecondCoins

@[expose] public section

/-!
# The extra half-scale coefficient at the last position

At the improved shift the half-scale letter contributes to the first
delay. The arithmetic accounts for both low bits in the first weight
and four letters in the second.
-/

namespace UnitDistance.Ihara.Eight
open Three Three.Operators
set_option autoImplicit false

variable {K B ι : Type} [Field K] [Ring B] [CharP B 2] [Algebra K B]
    {F : Flag K B} {x : ℕ → B} {D : ℕ → ℕ → ι → B} {S i k b : ℕ}

theorem second_admits (h : Laws F x D S) (hf : Ranks.Filtered F)
    (hki : k ≤ i) (hk : 10 ≤ k) (hs : 2*S < 2^(k-10))
    (hb : cut.a*2^i + cut.b*2^k + 2*S < cut.b*b)
    (hd : k < i → 2^(k+1) ∣ b) (he : k = i → b = 3*2^i) :
    Admits F (earlier K D S i (b+2^k)) (D i (b+2^k))
      (High.weight i (b-2*2^k)+3+1) 1 1 (x (k-1)) :=
  power_admits h hf hki (by omega) hd he (Nat.sub_le k 1)
    (second_coins hki hk hs hb hd he)

end UnitDistance.Ihara.Eight
