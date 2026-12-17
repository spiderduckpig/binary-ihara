module

public import UnitDistance.Ihara.Eight.Symbols.Transfer
public import UnitDistance.Ihara.Eight.Symbols.Companion
public import UnitDistance.Ihara.Eight.Readings

@[expose] public section

/-! PBW frames at all cyclic translates of the degree-seven place. -/
namespace UnitDistance.Ihara.Eight.Symbols
open UnitDistance.GroupAugmentation
open Three (seq Space singleLetter)
set_option autoImplicit false
set_option maxHeartbeats 240000
noncomputable section

variable {K P : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K] [Group P] [Finite P]
    {N L r : ℕ}

theorem adapted_of_cut {C : High.Cut} (hc : 191*C.b ≤ 64*C.a)
    (hp : IsPGroup 2 P) (hn : 8 ≤ N)
    (x : Fin 8 → A K P) (hx : ∀ i, x i ∈ power K P 1)
    (v : A K P →ₐ[K] Space K 6 C N r)
    (hv : ∀ i, v (x i) = singleLetter K 6 C N r i) (n : ℕ) :
    ∃ T : Delays.Frame (power K P), Adapted T (seq x n 0) (seq x n 1)
      (seq x n 6) (seq x n 5) (seq x n 4) :=
  adapted_of_readings (Eight.readings_of_cut (r:=r) hc hn n) hp (by omega) x hx v hv

theorem adapted (hp : IsPGroup 2 P) (hn : 12 ≤ N) (_hle : N ≤ L) (_hr : L < 2^r)
    (x : Fin 8 → A K P) (hx : ∀ i, x i ∈ power K P 1)
    (v : A K P →ₐ[K] Space K 6 cut N r)
    (hv : ∀ i, v (x i) = singleLetter K 6 cut N r i) (n : ℕ) :
    ∃ T : Delays.Frame (power K P), Adapted T (seq x n 0) (seq x n 1)
      (seq x n 6) (seq x n 5) (seq x n 4) :=
  adapted_of_readings (Eight.readings (r:=r) hn n) hp (by omega) x hx v hv

end
end UnitDistance.Ihara.Eight.Symbols
