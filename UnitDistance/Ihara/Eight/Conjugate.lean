module

public import UnitDistance.Ihara.Eight.ConjugateMain

@[expose] public section

/-!
# Delaying isolated multiples

Apply the joint estimate for the two factor weights. The left
coefficient pays its entire capped weight and the right derivative
loses one degree. An empty set of surviving splits gives an exact
kernel, with no truncation required.
-/
namespace UnitDistance.Ihara.Eight
open Three Three.Operators MulOpposite PowerSeries
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

variable {K B ι : Type} [Field K] [Ring B] [CharP B 2] [Algebra K B]
    {F : Flag K B} {x : ℕ → B} {D : ℕ → ℕ → ι → B}
    {S i k l a n b v p : ℕ}
variable (h : Laws F x D S) (hk : k ≤ i)
    (hb : cut.a*2^i + 2*S < cut.b*b)
    (hd : k < i → 2^(k+1) ∣ b) (he : k = i → b = 3*2^i)
include h

theorem split_term (hf : Ranks.Filtered F) {u : ℕ}
    (hpay : p+1 ≤ High.weight i u + High.weight k v) :
    entry x (2^k) u v • D i u ∈ Ranks.W F p := by
  refine Ranks.mem_W.mpr (fun j => ?_)
  have he' := entry_weight hf h.letter (le_rfl : 2^k ≤ 2^k) u v
  have hd' := Ranks.mem_W.mp (h.weight i u) j
  exact hf.anti (by omega : p ≤ High.weight k v + (High.weight i u - 1)) (hf.mul he' hd')

include hk hb hd he

theorem isolate_short (hf : Ranks.Filtered F) (hn : n < 2*2^k)
    (hpay : ∀ u v, u+v = b+2^k+n → ¬ aboveCut S i u → ¬ aboveCut S k v →
      p+1 ≤ High.weight i u + High.weight k v) :
    unop (coeff n (P x).inv) • D i (b+2^k) ∈
      earlier K D S i (b+2^k) ⊔ Ranks.W F p := by
  have he' := isolate h hk hb hd he hn
  let R : Submodule K (ι → B) := earlier K D S i (b+2^k) ⊔ Ranks.W F p
  have hR : earlier K D S i (b+2^k) ≤ R := le_sup_left
  have hW : Ranks.W F p ≤ R := le_sup_right
  have hs : isolated x D i (b+2^k) k (b+2^k+n) ∈ R := by
    apply isolate_into h hk hR (Nat.le_add_right _ _)
    · exact fun u v huv hu hv => hW (split_term h hf (hpay u v huv hu hv))
    intro u v huv hu hv
    apply hW
    apply split_term h hf
    rw [Nat.add_comm (High.weight k v)]
    exact hpay u v huv hu hv
  simpa only [sub_sub_cancel] using R.sub_mem hs (hR he')

theorem isolate_dead (hn : n < 2*2^k)
    (hpay : ∀ u v, u+v = b+2^k+n → ¬ aboveCut S i u → ¬ aboveCut S k v → False) :
    unop (coeff n (P x).inv) • D i (b+2^k) ∈ earlier K D S i (b+2^k) := by
  have hs := isolate_outside h hk (Nat.le_add_right (b+2^k) n) hpay
  simpa only [sub_sub_cancel] using Submodule.sub_mem _ hs (isolate h hk hb hd he hn)

end
end UnitDistance.Ihara.Eight
