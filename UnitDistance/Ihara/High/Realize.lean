module

public import UnitDistance.Ihara.Higher.Supply
public import UnitDistance.Ihara.High.Derivations
public import UnitDistance.Ihara.High.WildCore

@[expose] public section

/-!
# Local derivation supply for breaks between two and three

The representation at precision N determines the model. A family of lifts
of its letters to the augmentation ideal suffices to transfer the cost
bound for every target algebra in the definition of `Higher.Supplies`.
Coherent representations give such lifts by going to precision L.
-/

namespace UnitDistance.Ihara.High
open UnitDistance.GroupAugmentation Higher High.Cycling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2600

variable {K G P : Type} [Field K] [Algebra (ZMod 2) K] [CharP K 2]
    [Group G] [Group P] [Finite P]
    {d N L r m : ℕ} {C : Cut} {R : ℚ} {S : Finset (ℕ × ℕ)}

/-- For fixed lifted letters only the small representation and its span are needed. -/
theorem realize_of_span {τ : ℚ} (ht : 0 < τ) (hlt : τ < 1)
    (hP : IsPGroup 2 P) (hm : Nat.card P ≤ m) (hL : N ≤ L) (hr : L < 2^r)
    (p : G →* Space K d C N r) (hs : Submodule.span K (Set.range p) = ⊤)
    (η : Space K d C N r →ₐ[K] K) (hη : ∀ i, η (singleLetter K d C N r i) = 0)
    (hg : ∀ g, η (p g) = 1)
    (q : G →* P) (hq : Function.Surjective q)
    (v : A K P →ₐ[K] Space K d C N r) (hv : ∀ g, v (delta K (q g)) = p g)
    (z : Fin (d+2) → A K P) (hx : ∀ i, z i ∈ power K P 1)
    (hv' : ∀ i, v (z i) = singleLetter K d C N r i)
    (hS : ∀ j m, (j,m) ∈ S ↔ High.label C L j m)
    (hc : Ranks.cost (power K P)
      (⨆ c : Fin (d+1) × ↥S,
        Ranks.row K (Ranks.column d L r z c))
      τ m ≤ (((d+1:ℕ) : ℚ) * R) * Ranks.hilbert (power K P) τ m) :
    ∃ M : Model K G, Supplies M N m τ
      (((d+2:ℕ) : ℚ) * τ - ((d+1:ℕ) : ℚ) * R) := by
  have hspan (W : Submodule K (Space K d C N r)) (hw : ∀ g, p g ∈ W) : W = ⊤ := by
    apply top_unique
    rw [← hs]
    exact Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact hw g)
  refine ⟨Model.ofMonoid p hspan η hg,?_⟩
  intro B _ _ _ φ ε U hU hmU hnU h₁ hφ
  let : Algebra (ZMod 2) B := Algebra.compHom B (algebraMap (ZMod 2) K)
  let ρ : A K P →ₐ[K] B := φ.comp v
  have hz (i) : ρ (z i) = φ (singleLetter K d C N r i) := congrArg φ (hv' i)
  have ha (g : P) : ε (ρ (delta K g)) = 1 := by
    obtain ⟨g,rfl⟩ := hq g
    change ε (φ (v (delta K (q g)))) = 1
    rw [hv]
    exact (hφ (p g)).trans (hg g)
  have hf (n : ℕ) : Higher.F ρ n ≤ U n := by
    induction n with
    | zero => rw [hU.whole]; exact le_top
    | succ n ih =>
      apply Higher.F_step ρ
      intro a ha' g
      apply hU.mul (ih ha')
      apply (h₁ _).2
      rw [map_sub,map_one,← Higher.basis_eq,ha,sub_self]
  have hρ (n : ℕ) (a : A K P) (ha' : a ∈ power K P n) : ρ a ∈ U n :=
    hf n ⟨a,ha',rfl⟩
  exact High.derivations (R:=R) (z:=z) ht hlt η φ hη ρ hz hU hρ
    (Higher.terminal K P hP hm) hmU hnU hx hL hr hS hc

/-- A bound on the cost of the lifted columns gives the normalized supply
of derivations of a model of the full local group. -/
theorem realize_at {τ : ℚ} (ht : 0 < τ) (hlt : τ < 1)
    (hG : IsPGroup 2 G) (hP : IsPGroup 2 P) (hm : Nat.card P ≤ m)
    (hn : 0 < N) (hL : N ≤ L) (hr : L < 2^r)
    (π : ∀ j, G →* Space K d C j r) (hπ : High.Wild.Coherent d C L r π)
    (q : G →* P) (hq : Function.Surjective q)
    (u : Space K d C L r →ₐ[K] A K P) (v : A K P →ₐ[K] Space K d C N r)
    (hu : ∀ g, u (π L g) = delta K (q g))
    (hv : ∀ g, v (delta K (q g)) = π N g)
    (hv' : ∀ i, v (u (singleLetter K d C L r i)) = singleLetter K d C N r i)
    (hS : ∀ j m, (j,m) ∈ S ↔ High.label C L j m)
    (hc : Ranks.cost (power K P)
      (⨆ c : Fin (d+1) × ↥S,
        Ranks.row K (Ranks.column d L r (fun i => u (singleLetter K d C L r i)) c))
      τ m ≤ (((d+1:ℕ) : ℚ) * R) * Ranks.hilbert (power K P) τ m) :
    ∃ M : Model K G, Supplies M N m τ
      (((d+2:ℕ) : ℚ) * τ - ((d+1:ℕ) : ℚ) * R) := by
  obtain ⟨η,hη,hg⟩ := High.Wild.augmentation hG (π N) hn
  exact realize_of_span (R:=R) (S:=S) ht hlt hP hm hL hr (π N) (hπ.span N hn hL)
    η hη hg q hq v hv (fun i => u (singleLetter K d C L r i))
    (hπ.lift_aug hG (hn.trans_le hL) hu) hv' hS hc

/-- The specialization at the evaluation point for the 75/214 bound. -/
theorem realize
    (hG : IsPGroup 2 G) (hP : IsPGroup 2 P) (hm : Nat.card P ≤ m)
    (hn : 0 < N) (hL : N ≤ L) (hr : L < 2^r)
    (π : ∀ j, G →* Space K d C j r) (hπ : High.Wild.Coherent d C L r π)
    (q : G →* P) (hq : Function.Surjective q)
    (u : Space K d C L r →ₐ[K] A K P) (v : A K P →ₐ[K] Space K d C N r)
    (hu : ∀ g, u (π L g) = delta K (q g))
    (hv : ∀ g, v (delta K (q g)) = π N g)
    (hv' : ∀ i, v (u (singleLetter K d C L r i)) = singleLetter K d C N r i)
    (hS : ∀ j m, (j,m) ∈ S ↔ High.label C L j m)
    (hc : Ranks.cost (power K P)
      (⨆ c : Fin (d+1) × ↥S,
        Ranks.row K (Ranks.column d L r (fun i => u (singleLetter K d C L r i)) c))
      High.t m ≤ (((d+1:ℕ) : ℚ) * R) * Ranks.hilbert (power K P) High.t m) :
    ∃ M : Model K G, Supplies M N m High.t
      (((d+2:ℕ) : ℚ) * High.t - ((d+1:ℕ) : ℚ) * R) :=
  realize_at t_pos t_lt hG hP hm hn hL hr π hπ q hq u v hu hv hv' hS hc

end
end UnitDistance.Ihara.High
