module

public import UnitDistance.Ihara.High.Different
public import UnitDistance.Ihara.High.WildLift
public import UnitDistance.Ihara.High.Realize
public import UnitDistance.Ihara.Higher.Covers
public import UnitDistance.Ihara.Sites.Field

@[expose] public section

/-!
# Converting local row estimates to local tower data

The upper break and the derivation estimate come from the same field.
The depth depends only on the residue degree and requested precision.
The evaluation point and finite enumeration of equations can be changed
without altering the realization argument.
-/

namespace UnitDistance.Ihara.High
open Higher GroupAugmentation
open BinaryTower.Presentation (eval)
open Sites (Universal)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

def charge (C : Cut) : ℚ := 1 + (C.a:ℚ)/C.b

def RowEstimate (d n : ℕ) (τ : ℚ) (C : Cut) (price : ℚ)
    (S : ℕ → Finset (ℕ × ℕ)) : Prop :=
  ∀ {P : Type} [Group P] [Finite P] {N L r : ℕ},
    IsPGroup 2 P → Nat.card P ≤ L → n ≤ N → N ≤ L → L < 2^r →
    ∀ x : Fin (d+2) → A Universal P, (∀ i, x i ∈ power Universal P 1) →
      (∀ p ∈ Cycling.constraints d C L (2^r), eval x p = 0) →
    ∀ v : A Universal P →ₐ[Universal] Cycling.Space Universal d C N r,
      (∀ i, v (x i) = Cycling.singleLetter Universal d C N r i) →
      Ranks.cost (power Universal P)
        (⨆ c : Fin (d+1) × ↥(S L), Ranks.row Universal (Ranks.column d L r x c))
        τ L ≤ (((d+1:ℕ) : ℚ) * price) * Ranks.hilbert (power Universal P) τ L

theorem local_data (B : Type) [Field B] [Finite B] [CharP B 2] {d n : ℕ}
    (hb : Nat.card B = 2^(d+1)) {τ : ℚ} (ht : 0 < τ) (hlt : τ < 1)
    {C : Cut} {p : ℚ} {S : ℕ → Finset (ℕ × ℕ)}
    (hs : ∀ L j m, (j,m) ∈ S L ↔ label C L j m) (cost : RowEstimate d n τ C p S)
    {N L : ℕ} (hN : 0 < N) (hn : n ≤ N) (hl : Wild.depth d N ≤ L) :
    LocalData Universal B N L τ (charge C) (((d+2:ℕ) : ℚ) * τ - ((d+1:ℕ) : ℚ) * p) := by
  letI : Fintype B := Fintype.ofFinite _
  have hb' : Fintype.card B = 2^(d+1) := by rwa [← Nat.card_eq_fintype_card]
  have hle := (Wild.le_depth d N).trans hl
  have hr : L < 2^L := Nat.lt_two_pow_self
  obtain ⟨E,hf,hg,hG,hlim,h⟩ := Wild.local_lift B d C hb' hN hl hr
  letI := Different.algebra B E
  letI := Different.finite B E
  obtain ⟨e⟩ := Sites.embed B E
  refine ⟨model B E hlim,rfl,?_⟩
  obtain ⟨π,hπ,P,grp,hfin,hP,hPL,q,hq,u,v,hu,hv,hv'⟩ := h Universal e
  have hx := hπ.lift_aug hG (hN.trans_le hle) hu
  have hcost := cost hP hPL.le hn hle hr
    (fun i => u (Cycling.singleLetter Universal d C L L i)) hx (Wild.lift_relations u) v hv'
  exact realize_at (R:=p) (S:=S L) ht hlt hG hP hPL.le hN hle hr
    π hπ q hq u v hu hv hv' (hs L) hcost

theorem quartic_local_data (B : Type) [Field B] [Finite B] [CharP B 2]
    (hb : Nat.card B = 2^4) {τ : ℚ} (ht : 0 < τ) (hlt : τ < 1)
    {C : Cut} {p : ℚ} {S : ℕ → Finset (ℕ × ℕ)}
    (hs : ∀ L j m, (j,m) ∈ S L ↔ label C L j m)
    {n N L : ℕ} (cost : RowEstimate 3 n τ C p S)
    (hN : 0 < N) (hn : n ≤ N) (hl : Wild.depth 3 N ≤ L) :
    LocalData Universal B N L τ (charge C) (5 * τ - 4 * p) := by
  have hw := local_data B hb ht hlt hs cost hN hn hl
  rw [show ((3+1:ℕ) : ℚ) = 4 by decide +kernel,
      show ((3+2:ℕ) : ℚ) = 5 by decide +kernel] at hw
  exact hw

end
end UnitDistance.Ihara.High
