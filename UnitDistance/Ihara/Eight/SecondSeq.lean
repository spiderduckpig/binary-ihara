module

public import UnitDistance.Ihara.Eight.CompanionSeq
public import UnitDistance.Ihara.Eight.Second

@[expose] public section

/-!
# First delay of the second folded letter

At a zero gap the extra coefficient has leading letter of weight K/2.
Under folding this is the second letter of the residue sequence.
-/
namespace UnitDistance.Ihara.Eight
open Three Three.Operators
set_option autoImplicit false
noncomputable section

variable {K B ι : Type} [Field K] [Ring B] [CharP B 2] [Algebra K B] [Algebra (ZMod 2) B]
    {F : Flag K B} {x : Fin 8 → B} {D : ℕ → ℕ → ι → B}
    {S i k k₀ t b r : ℕ}

theorem second_seq (h : Laws F (revOrbit r x) D S) (hf : Ranks.Filtered F)
    (hx : ∀ j, x j ∈ F 1) (hki : k ≤ i) (hk : 10 ≤ k) (hs : 2*S < 2^(k-10))
    (hb : cut.a*2^i + cut.b*2^k + 2*S < cut.b*b)
    (hd : k < i → 2^(k+1) ∣ b) (he : k = i → b = 3*2^i) (hkt : k = k₀ + 7*t) :
    Admits F (earlier K D S i (b+2^k)) (D i (b+2^k))
      (High.weight i (b-2*2^k)+3+1) 1 1 (seq x k₀ 1) :=
  (second_admits h hf hki hk hs hb hd he).of_diff hf
    (back_letter hf hx r hkt (by omega : 1 ≤ k)).diff

end
end UnitDistance.Ihara.Eight
