module

public import UnitDistance.Ihara.Three.RawImage
public import UnitDistance.Ihara.Higher.Supply
public import UnitDistance.Ihara.High.Derivations

@[expose] public section

/-!
# Realizing reversed Taylor rows for an arbitrary upper break

Use a representation spanning the reversed presentation at precision N.
Both truncations use the same upper break C. A lift of
each letter to the local group algebra allows the weighted row estimate
at L to be applied to every filtered target of the model at N.
-/

namespace UnitDistance.Ihara.Three
open UnitDistance.GroupAugmentation Higher
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 2600

variable {K G P : Type} [Field K] [Algebra (ZMod 2) K] [CharP K 2]
    [Group G] [Group P] [Finite P]
    {d N L r m : ℕ} {R : ℚ}

/-- A per-translate bound for the lifted rows supplies derivations at the
same rational evaluation point for a model of the full local group. -/
theorem realize_raw {C : High.Cut} {τ : ℚ} (ht : 0 < τ) (hlt : τ < 1)
    (hP : IsPGroup 2 P) (hm : Nat.card P ≤ m) (hL : N ≤ L) (hr : L < 2^r)
    (p : G →* Space K d C N r) (hs : Submodule.span K (Set.range p) = ⊤)
    (η : Space K d C N r →ₐ[K] K) (hη : ∀ i, η (singleLetter K d C N r i) = 0)
    (hg : ∀ g, η (p g) = 1)
    (q : G →* P) (hq : Function.Surjective q)
    (v : A K P →ₐ[K] Space K d C N r) (hv : ∀ g, v (delta K (q g)) = p g)
    (z : Fin (d+2) → A K P) (hx : ∀ i, z i ∈ power K P 1)
    (hv' : ∀ i, v (z i) = singleLetter K d C N r i)
    (hc : Ranks.cost (power K P)
      (Ranks.raw K z (constraints d C L (2^r)))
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
  let x := fun i => φ (singleLetter K d C N r i)
  have hz (i) : ρ (z i) = x i := congrArg φ (hv' i)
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
  have hxU (i) : x i ∈ U 1 := by
    rw [← hz i]
    exact hρ 1 _ (hx i)
  have he : Ranks.raw K z (constraints d C L (2^r)) =
      ⨆ b : ↥(constraints d C L (2^r)), Ranks.row K (Ranks.D z b.val) := by
    apply le_antisymm
    · refine iSup_le fun a => iSup_le fun ha => le_iSup_of_le ⟨a,ha⟩ le_rfl
    · exact iSup_le fun a => le_iSup_of_le a.val (le_iSup_of_le a.property le_rfl)
  rw [he] at hc
  have h := High.derivations_of_rows ht hlt (constraints d C N (2^r))
    η φ hη x (fun _ => rfl) ρ hU hρ (Higher.terminal K P hP hm) hmU
    (fun b : ↥(constraints d C L (2^r)) => Ranks.D z b.val)
    (fun h0 => Three.raw_image ρ hz hU hnU hxU hL hr h0) hc
  rw [Fintype.card_fin] at h
  exact h

end
end UnitDistance.Ihara.Three
