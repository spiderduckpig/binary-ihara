module

public import UnitDistance.Ihara.Eight.CompanionEstimate
public import UnitDistance.Ihara.Eight.ShortCoins

@[expose] public section

/-!
# Companion row and its delayed initial products

A zero gap improves the order of the row itself. A positive gap instead
allows the last block of the inverse series to be reused once. The
next block is a permanent relation in either case.
-/
namespace UnitDistance.Ihara.Eight
open Three Three.Operators
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

variable {K B ι : Type} [Field K] [Ring B] [CharP B 2] [Algebra K B]
    {F : Flag K B} {x : ℕ → B} {D : ℕ → ℕ → ι → B}
    {S i k b p q : ℕ}
variable (h : Laws F x D S) (hf : Ranks.Filtered F)
    (hki : k ≤ i) (hk : 10 ≤ k) (hs : 2*S < 2^(k-10)) (hp : p ≤ 9)
    (hb : cut.a*2^i + cut.b*2^(k-p) + 2*S < cut.b*b)
    (hd : k < i → 2^(k+1) ∣ b) (he : k = i → b = 3*2^i)
include h hf hki hk hs hp hb hd he

theorem initial_degree :
    D i (b+2^k) ∈ earlier K D S i (b+2^k) ⊔
      Ranks.W F (High.weight i (b-2*2^k)+3+Prices.bonus p-1) := by
  apply base_degree h hf hki (by omega) hd he _ (by omega)
  intro u v huv hu hv
  have hr := short_coins' hki hk hs hp hb hd he (Nat.zero_le p)
  rw [Nat.sub_zero,pow_succ',Nat.sub_self] at hr
  have hh := hr u v huv hu hv
  simpa only [Prices.bonus,Nat.mul_zero,Nat.add_zero,eq_comm (a:=0)] using hh

theorem initial_dead (q : ℕ) :
    Admits F (earlier K D S i (b+2^k)) (D i (b+2^k))
      (High.weight i (b-2*2^k)+3+Prices.bonus p) q (p+1)
      (initialP (back x k) (p+1)) :=
  block_exact h hf hki (by omega) hd he (by omega) (short_dead' hki hk hs hp hb hd he) _ _

theorem initial_short (hq : 1 ≤ q) :
    Admits F (earlier K D S i (b+2^k)) (D i (b+2^k))
      (High.weight i (b-2*2^k)+3+Prices.bonus p) q (Prices.stage p q)
      (initialP (back x k) (Prices.stage p q)) := by
  by_cases hn : Prices.stage p q = p+1
  · rw [hn]
    exact initial_dead h hf hki hk hs hp hb hd he q
  have hn' : Prices.stage p q ≤ p := by have := Prices.stage_le p q; omega
  refine block_admits h hf hki (by omega) hd he (by omega) ?_
  intro u v huv hu hv
  exact (stage_order _ (by omega) hq hn).trans
    (short_coins' hki hk hs hp hb hd he hn' u v huv hu hv)

end
end UnitDistance.Ihara.Eight
