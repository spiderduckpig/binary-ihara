module

public import UnitDistance.Ihara.Eight.Symbols.Interface
public import UnitDistance.Ihara.Three.Symbols

@[expose] public section

/-! The terminal companion also uses the smaller three-letter frame.
The same local representation supplies it at every cyclic translate. -/
namespace UnitDistance.Ihara.Eight.Symbols
open UnitDistance.GroupAugmentation
open Three (seq Space singleLetter)
set_option autoImplicit false
noncomputable section

theorem adapted_three {K P : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    [Group P] [Finite P] {N L r : ℕ}
    (hp : IsPGroup 2 P) (hn : 12 ≤ N) (_hle : N ≤ L) (_hr : L < 2^r)
    (x : Fin 8 → A K P) (hx : ∀ i, x i ∈ power K P 1)
    (v : A K P →ₐ[K] Space K 6 cut N r)
    (hv : ∀ i, v (x i) = singleLetter K 6 cut N r i) (n : ℕ) :
    ∃ T : Delays.Frame (power K P),
      Three.Symbols.Adapted T (seq x n 0) (seq x n 1) (seq x n 2) :=
  Three.Symbols.adapted_of_cut (C:=cut) (by decide +kernel) hp (by omega) x hx v hv n

end
end UnitDistance.Ihara.Eight.Symbols
