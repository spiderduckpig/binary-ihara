module

public import UnitDistance.Ihara.Eight.Back
public import UnitDistance.Ihara.Eight.Earlier.Basic
public import UnitDistance.Ihara.Eight.Kernel
public import UnitDistance.Ihara.Eight.Recurrence.Companion
public import UnitDistance.Ihara.Eight.SecondSeq
public import UnitDistance.Ihara.Eight.Sums.Basic
public import UnitDistance.Ihara.Eight.Types

@[expose] public section

/-!
# Cost of an individual companion

The last temporary product supplies one more delay at positive gaps.
At gap zero the improved row degree and the extra letter at the first
delay are both required. The side products are exact kernel elements
after lifting, so they are available at the terminal cutoff L.
-/

namespace UnitDistance.Ihara.Eight
open Three Three.Operators Ranks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K B ι : Type} [Field K] [Ring B] [CharP B 2] [Algebra K B]
    [Algebra (ZMod 2) B] [FiniteDimensional K B] {F : Flag K B}
    {x : Fin 8 → B} {D : ℕ → ℕ → ι → B} {S i j k m L r : ℕ}

private theorem last_stage {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    Prices.stage p (if q=p then q+1 else q) = q := by
  unfold Prices.stage
  split_ifs <;> omega

private theorem companion_at_gap {p b : ℕ} (hf : Filtered F) (hl : F L = ⊥)
    (hx : ∀ a, x a ∈ F 1) (laws : Laws F (revOrbit r x) D S)
    (h : ∀ a, ∃ T : Delays.Frame F, Adapted T (seq x a 0) (seq x a 1)
      (seq x a 6) (seq x a 5) (seq x a 4))
    (h3 : ∀ a, ∃ T : Delays.Frame F, Three.Symbols.Adapted T (seq x a 0) (seq x a 1) (seq x a 2))
    (hki : k ≤ i) (hk : 10 ≤ k) (hs : 2*S < 2^(k-10)) (hp : p ≤ 9)
    (hb : cut.a*2^i + cut.b*2^(k-p) + 2*S < cut.b*b)
    (hd : k < i → 2^(k+1) ∣ b) (he : k = i → b = 3*2^i) :
    inc F (earlier K D S i (b+2^k)) (D i (b+2^k)) Prices.t L ≤
      Prices.t^(High.weight i (b-2*2^k)+3) * Prices.u Prices.t p * hilbert F Prices.t L := by
  let := earlier_finite laws hf hl i (b+2^k)
  have hkt : k = k + 7*0 := rfl
  refine Recurrence.companion hf hl Prices.t_pos Prices.t_lt
    (earlier_stable K D S i (b+2^k)) (High.weight i (b-2*2^k)+3) p (by omega)
    (initial_degree laws hf hki hk hs hp hb hd he) h k ?_ ?_ ?_ h3 ?_
  · intro q hq hqp
    have hu : 1 ≤ (if q=p then q+1 else q) := by split <;> omega
    have hw := initial_short_seq laws hf hx hki hk hs hp hb hd he hu hkt
    rwa [last_stage hq hqp] at hw
  · exact initial_dead_seq laws hf hx hki hk hs hp hb hd he L hkt
  · intro v hv a ha
    have hav := (le_min_iff.mp ha).1
    have hvk : v ≤ k := by omega
    have hs' : S < 2^(k-v) :=
      (show S < 2^(k-10) by omega).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    exact (kernel_initial laws hki (by omega) hd he hf hav hvk hs' L _).of_diff hf
      (back_initial hf hx r hkt hvk hav)
  · intro hp0
    subst p
    exact second_seq laws hf hx hki hk hs hb hd he hkt

/-- Charge the weight attached to an arbitrary non-anchor label. -/
theorem companion_bound (hf : Filtered F) (hl : F L = ⊥) (hx : ∀ a, x a ∈ F 1)
    (laws : Laws F (revOrbit r x) D S)
    (h : ∀ a, ∃ T : Delays.Frame F, Adapted T (seq x a 0) (seq x a 1)
      (seq x a 6) (seq x a 5) (seq x a 4))
    (h3 : ∀ a, ∃ T : Delays.Frame F, Three.Symbols.Adapted T (seq x a 0) (seq x a 1) (seq x a 2))
    (hi : i = j+k) (hk : 10 ≤ k) (hs : 2*S < 2^(k-10))
    (hlabel : High.label cut L j m) (ha : Code.anchor (typeIndex j m) = false) :
    inc F (earlier K D S i (m*2^k)) (D i (m*2^k)) Prices.t L ≤
      rowPrice j m * hilbert F Prices.t L := by
  obtain ⟨hp,hb,hd,he,hw⟩ := companion_scaled hlabel ha hi hk hs
  have hm : 3 < m := (typeIndex_companion hlabel ha).1
  have hrow : m*2^k = (m-1)*2^k+2^k := by
    rw [← Nat.succ_mul,show (m-1).succ = m by omega]
  rw [rowPrice_companion ha, ← hw, hrow]
  exact companion_at_gap hf hl hx laws h h3 (by omega) hk hs hp hb hd he

end
end UnitDistance.Ihara.Eight
