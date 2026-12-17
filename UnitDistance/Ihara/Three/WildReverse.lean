module

public import UnitDistance.Ihara.Three.WildReverseBase
public import UnitDistance.Ihara.High.WildLift
public import UnitDistance.Ihara.Three.Opposite

@[expose] public section

/-!
# Reversed local Galois representations

Invert group elements when transporting the action. Simultaneous
inversion in the finite group algebra lets the lift and its projection
use the original finite quotient, with the same depth and cardinality.
-/
namespace UnitDistance.Ihara.Three
open UnitDistance.BinaryTower.Presentation
open UnitDistance.GroupAugmentation MulOpposite Reversal
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 3000
noncomputable section

section
variable {d L r : ℕ} {C : High.Cut} {M : Type} [Field M] [Algebra k M]

theorem lift_relations {R : Type} [Ring R] [Algebra M R] [Algebra k R]
    (u : Space M d C L r →ₐ[M] R) (p : Free (Fin (d+2)))
    (hp : p ∈ constraints d C L (2^r)) :
    eval (fun i => u (singleLetter M d C L r i)) p = 0 := by
  obtain ⟨a,ha,rfl⟩ := hp
  let ψ : High.Cycling.Space M d C L r →ₐ[M] Rᵐᵒᵖ :=
    AlgHom.opComm.symm (u.comp (reverseEquiv M d C L r).symm.toAlgHom)
  have he : (fun i => ψ (High.Cycling.singleLetter M d C L r i)) =
      fun i => op (u (singleLetter M d C L r i)) := by
    funext i
    change op (u ((reverseEquiv M d C L r).symm (op _))) = _
    rw [reverseEquiv_symm_single]
  have h := High.Wild.lift_relations ψ a ha
  rw [he] at h
  rw [eval_rev,h,unop_zero]

end

theorem reverse_lift {M G P : Type} [Field M] [Algebra (ZMod 2) M] [CharP M 2]
    [Group G] [Group P] {d N L r : ℕ} {C : High.Cut}
    (hG : IsPGroup 2 G) (hn : 0 < N) (hl : N ≤ L)
    (π : ∀ j, G →* High.Cycling.Space M d C j r) (hπ : High.Wild.Coherent d C L r π)
    (q : G →* P)
    (u : High.Cycling.Space M d C L r →ₐ[M] A M P)
    (v : A M P →ₐ[M] High.Cycling.Space M d C N r)
    (hu : ∀ g, u (π L g) = delta M (q g))
    (hv : ∀ g, v (delta M (q g)) = π N g)
    (hv' : ∀ i, v (u (High.Cycling.singleLetter M d C L r i)) =
      High.Cycling.singleLetter M d C N r i) :
    ∃ p : G →* Three.Space M d C N r, Submodule.span M (Set.range p) = ⊤ ∧
    ∃ η : Three.Space M d C N r →ₐ[M] M,
      (∀ i, η (Three.singleLetter M d C N r i) = 0) ∧ (∀ g, η (p g) = 1) ∧
    ∃ v' : A M P →ₐ[M] Three.Space M d C N r, (∀ g, v' (delta M (q g)) = p g) ∧
    ∃ z : Fin (d+2) → A M P, (∀ i, z i ∈ power M P 1) ∧
      (∀ i, v' (z i) = Three.singleLetter M d C N r i) ∧
      (∀ x ∈ Three.constraints d C L (2^r), eval z x = 0) := by
  let e := reverseEquiv M d C N r
  let e' := reverseEquiv M d C L r
  let v' := e.symm.toAlgHom.comp (v.op.comp (twist M P))
  let u' := (untwist M P).comp (u.op.comp e'.toAlgHom)
  have hu' (i) : u' (singleLetter M d C L r i) =
      untwist M P (op (u (High.Cycling.singleLetter M d C L r i))) := by
    change untwist M P (u.op (reverseEquiv M d C L r _)) = _
    rw [reverseEquiv_single]
    rfl
  obtain ⟨η,hη,hg⟩ := High.Wild.augmentation hG (π N) hn
  refine ⟨pull e (π N),pull_span e (π N) (hπ.span N hn hl),
    character e η,?_,?_,v',?_,fun i => u' (singleLetter M d C L r i),?_,?_,
    lift_relations u'⟩
  · intro i
    rw [character_apply,show e = reverseEquiv M d C N r from rfl,reverseEquiv_single,
      unop_op,hη]
  · intro g
    rw [character_apply,pull_apply,AlgEquiv.apply_symm_apply,unop_op,hg]
  · intro g
    change e.symm (v.op (twist M P (delta M (q g)))) = _
    rw [twist_delta,← map_inv q]
    change e.symm (op (v (delta M (q g⁻¹)))) = _
    rw [hv,pull_apply]
  · intro i
    change u' (singleLetter M d C L r i) ∈ _
    rw [hu']
    exact untwist_mem M P (hπ.lift_aug hG (hn.trans_le hl) hu i)
  · intro i
    change v' (u' (singleLetter M d C L r i)) = _
    rw [hu']
    change e.symm (v.op (twist M P (untwist M P (op _)))) = _
    rw [twist_untwist]
    change (reverseEquiv M d C N r).symm
      (op (v (u (High.Cycling.singleLetter M d C L r i)))) = _
    rw [hv',reverseEquiv_symm_single]

open BinaryTower.Slope.Coordinates (Laurent)
open BinaryTower.Ramification.Local (laurentBase)

/-- A local field for the reversed constraints, valid simultaneously for
all coefficient field embeddings. The quotient group is chosen after
the embedding, with an upper bound fixed before constructing the field. -/
theorem local_lift (B : Type) [Field B] [Fintype B] [CharP B 2]
    (d : ℕ) (C : High.Cut) (hb : Fintype.card B = 2^(d+1))
    {N L r : ℕ} (hn : 0 < N) (hl : High.Wild.depth d N ≤ L) (hr : L < 2^r) :
    let K := Laurent B
    ∃ E : IntermediateField K (AlgebraicClosure K),
      ∃ _fin : FiniteDimensional K E, IsGalois K E ∧ IsPGroup 2 Gal(E/K) ∧
      High.Limited (laurentBase B) (E:=E) C ∧
      ∀ (M : Type) [Field M] [Algebra k M] [CharP M 2], (E →+* M) →
        ∃ (P : Type) (_ : Group P) (_ : Finite P), IsPGroup 2 P ∧ Nat.card P < L ∧
        ∃ q : Gal(E/K) →* P, Function.Surjective q ∧
        ∃ p : Gal(E/K) →* Space M d C N r, Submodule.span M (Set.range p) = ⊤ ∧
        ∃ η : Space M d C N r →ₐ[M] M,
          (∀ i, η (singleLetter M d C N r i) = 0) ∧ (∀ g, η (p g) = 1) ∧
        ∃ v : A M P →ₐ[M] Space M d C N r, (∀ g, v (delta M (q g)) = p g) ∧
        ∃ z : Fin (d+2) → A M P, (∀ i, z i ∈ power M P 1) ∧
          (∀ i, v (z i) = singleLetter M d C N r i) ∧
          (∀ x ∈ constraints d C L (2^r), eval z x = 0) := by
  obtain ⟨E,hf,hg,hG,hlim,h⟩ := High.Wild.local_lift B d C hb hn hl hr
  refine ⟨E,hf,hg,hG,hlim,?_⟩
  intro M _ _ _ e
  obtain ⟨π,hπ,P,grp,hfin,hP,hPL,q,hq,u,v,hu,hv,hv'⟩ := h M e
  exact ⟨P,grp,hfin,hP,hPL,q,hq,
    reverse_lift hG hn ((High.Wild.le_depth d N).trans hl) π hπ q u v hu hv hv'⟩

end
end UnitDistance.Ihara.Three
