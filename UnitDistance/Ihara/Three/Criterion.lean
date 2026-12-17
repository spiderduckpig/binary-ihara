module

public import UnitDistance.Ihara.Three.RawRealize
public import UnitDistance.Ihara.Three.WildReverse
public import UnitDistance.Ihara.Three.Seed
public import UnitDistance.Ihara.High.LocalData
public import UnitDistance.Ihara.Higher.Asymptotic
public import UnitDistance.Ihara.Index.Elliptic

@[expose] public section

/-!
# A degree-seven criterion with five split rational points

A weighted cost bound for the derivatives of the full reversed
presentation yields an unbounded family of curves on a common
elliptic base. The upper break and the cost are both parameters.
-/

namespace UnitDistance.Ihara.Three
open Higher GroupAugmentation
open BinaryTower.Presentation (eval)
open Sites (Universal)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

def Estimate (C : High.Cut) (τ price : ℚ) : Prop :=
  ∀ {P : Type} [Group P] [Finite P] {N L r : ℕ},
    IsPGroup 2 P → Nat.card P ≤ L → 12 ≤ N → N ≤ L → L < 2^r →
    ∀ x : Fin 8 → A Universal P, (∀ i, x i ∈ power Universal P 1) →
      (∀ p ∈ constraints 6 C L (2^r), eval x p = 0) →
    ∀ v : A Universal P →ₐ[Universal] Space Universal 6 C N r,
      (∀ i, v (x i) = singleLetter Universal 6 C N r i) →
      Ranks.cost (power Universal P) (Ranks.raw Universal x (constraints 6 C L (2^r)))
        τ L ≤ 7 * price * Ranks.hilbert (power Universal P) τ L

theorem local_data (B : Type) [Field B] [Finite B] [CharP B 2] (hb : Nat.card B = 2^7)
    {C : High.Cut} {τ price : ℚ} (ht : 0 < τ) (hlt : τ < 1)
    (cost : Estimate C τ price) {N L : ℕ} (hn : 12 ≤ N) (hl : High.Wild.depth 6 N ≤ L) :
    LocalData Universal B N L τ (High.charge C) (8*τ - 7*price) := by
  let : Fintype B := Fintype.ofFinite _
  have hb' : Fintype.card B = 2^(6+1) := by rwa [← Nat.card_eq_fintype_card]
  have hle := (High.Wild.le_depth 6 N).trans hl
  have hr : L < 2^L := Nat.lt_two_pow_self
  obtain ⟨E,hf,hg,hG,hlim,h⟩ := local_lift B 6 C hb' (by omega) hl hr
  let := Different.algebra B E
  let := Different.finite B E
  obtain ⟨e⟩ := Sites.embed B E
  refine ⟨High.model B E hlim,rfl,?_⟩
  obtain ⟨P,grp,hfin,hP,hPL,q,hq,p,hs,η,hη,hg',v,hv,z,hx,hz,h0⟩ := h Universal e
  have hc := cost hP hPL.le hn hle hr z hx h0 v hz
  have hw := realize_raw (R:=price) ht hlt hP hPL.le hle hr p hs η hη hg' q hq v hv z hx hz
    (by rw [show ((6+1:ℕ) : ℚ) = 7 by decide +kernel]; exact hc)
  rw [show ((6+1:ℕ) : ℚ) = 7 by decide +kernel,
      show ((6+2:ℕ) : ℚ) = 8 by decide +kernel] at hw
  exact hw

theorem layers {C : High.Cut} {τ price : ℚ} (ht : 0 < τ) (hlt : τ < 1)
    (htest : 1 - 3*τ + 7*price < 0) (cost : Estimate C τ price) :
    Higher.Layers 5 (7*High.charge C/2) := by
  obtain ⟨s⟩ := seed
  have hg : Higher.Geometry s := by
    intro W r D
    simpa only [Higher.slope,Nat.cast_zero,zero_add] using Index.chart_cover s W r D
  let b := fun _ : Unit => High.charge C
  let gain := fun _ : Unit => 8*τ - 7*price
  have bal : 1 + (Fintype.card Unit + (5-1) : ℕ) * τ ≤ ∑ j, gain j := by
    simp [gain]
    linarith only [htest]
  have he : Higher.slope (fun _ : Unit => 7) b 0 = 7*High.charge C/2 := by
    simp [Higher.slope,b]
  rw [← he]
  refine Higher.layers (k:=Universal) (n₀:=12) s hg ht hlt b gain bal ?_
  intro N hn
  refine ⟨High.Wild.depth 6 N, High.Wild.le_depth 6 N, ?_⟩
  intro j
  exact local_data _ (s.wild_card j) ht hlt cost hn le_rfl

end
end UnitDistance.Ihara.Three
