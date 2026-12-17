module

public import UnitDistance.Ihara.Eight.EarlierSum
public import UnitDistance.Ihara.Eight.ShiftRows
public import UnitDistance.Ihara.Eight.AnchorBound
public import UnitDistance.Ihara.Eight.CompanionBound
public import UnitDistance.Ihara.Eight.Symbols
public import UnitDistance.Ihara.Eight.Prices
public import UnitDistance.Ihara.Induction.Comparison
public import UnitDistance.Ihara.Higher.Powers

@[expose] public section

/-!
# Cost of the reversed presentation at the thirteen-level cut

Compare arbitrarily many translates of the folded row space with the
span of independent derivatives. A single high position is enough for
the upper estimate. Its nonzero increments inject into the integer
labels and admit either the anchor or the companion price.
-/

namespace UnitDistance.Ihara.Eight
open Three (Flag constraints seq Space singleLetter)
open BinaryTower.Presentation (eval)
open GroupAugmentation
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

variable {K B P : Type} [Field K] [Ring B] [Algebra K B] [Algebra (ZMod 2) B]
    [CharP B 2] [FiniteDimensional K B] {F : Flag K B} {N L r : ℕ}
    {x : Fin 8 → B}

theorem folded_bound (hf : Ranks.Filtered F) (hl : F L = ⊥)
    (hx : ∀ i, x i ∈ F 1) (hr : L < 2^r)
    (h0 : ∀ p ∈ constraints 6 cut L (2^r), eval x p = 0)
    (h : ∀ n, ∃ T : Delays.Frame F, Adapted T (seq x n 0) (seq x n 1)
        (seq x n 6) (seq x n 5) (seq x n 4))
    (h3 : ∀ n, ∃ T : Delays.Frame F, Three.Symbols.Adapted T
        (seq x n 0) (seq x n 1) (seq x n 2)) :
    Ranks.cost F (Ranks.raw K x (constraints 6 cut L (2^r))) Prices.t L ≤
      7 * Prices.R * Ranks.hilbert F Prices.t L := by
  let S := High.slack cut (L+2) L L
  let M := large S L (10 + Nat.clog 2 (2*S+1))
  have laws := wide_laws hf hx h0
  rw [mul_assoc]
  apply raw_cost_of_step (M:=M) hf hl hx hr h0 Prices.t_pos Prices.t_lt
  intro _ i hi
  refine laws.past_step_le hf hl hi (Ranks.hilbert_nonneg F Prices.t_pos Prices.t_lt L) ?_
  intro j k m hik hk hs hlabel _
  cases ha : Code.anchor (typeIndex j m) with
  | true => exact anchor_bound hf hl hx laws h hik hk hs hlabel ha
  | false => exact companion_bound hf hl hx laws h h3 hik hk hs hlabel ha

variable [CharP K 2] [Algebra (ZMod 2) K] [Group P] [Finite P]

theorem row_bound (hp : IsPGroup 2 P) (hm : Nat.card P ≤ L)
    (hn : 12 ≤ N) (hle : N ≤ L) (hr : L < 2^r)
    (x : Fin 8 → A K P) (hx : ∀ j, x j ∈ power K P 1)
    (h0 : ∀ p ∈ constraints 6 cut L (2^r), eval x p = 0)
    (v : A K P →ₐ[K] Space K 6 cut N r)
    (hv : ∀ i, v (x i) = singleLetter K 6 cut N r i) :
    Ranks.cost (power K P) (Ranks.raw K x (constraints 6 cut L (2^r))) Prices.t L ≤
      7 * Prices.R * Ranks.hilbert (power K P) Prices.t L := by
  let : CharP (A K P) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (A K P)).injective 2
  exact folded_bound (Induction.power_filtered K P) (Higher.terminal K P hp hm) hx hr h0
    (Symbols.adapted hp hn hle hr x hx v hv) (Symbols.adapted_three hp hn hle hr x hx v hv)

end
end UnitDistance.Ihara.Eight
