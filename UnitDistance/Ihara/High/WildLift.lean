module

public import UnitDistance.Ihara.High.WildLocal

@[expose] public section

/-!
# Lifting the higher-break coordinates to a finite group algebra

The size bound and the diagonal allow a single finite quotient of the
entire Galois group at each prescribed degree. On composing with the
smaller truncation, the lifted coordinates become the original letters.
-/
namespace UnitDistance.Ihara.High.Wild
open UnitDistance.BinaryTower.Presentation
open UnitDistance.BinaryTower.Presentation.Cycling (expand coeR)
open UnitDistance.BinaryTower.Slope.Coordinates (Laurent)
open UnitDistance.BinaryTower.Ramification.Local (laurentBase)
open UnitDistance.GroupAugmentation
open UnitDistance.Ihara.High.Cycling
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 3000
noncomputable section

variable {d L N r : ℕ} {C : Cut}
    {G M : Type} [Group G] [Field M] [Algebra k M] [CharP M 2]
    {π : ∀ m, G →* Space M d C m r}

theorem Coherent.lift_of_small [Finite G] (h : Coherent d C L r π) (hp : IsPGroup 2 G)
    (hn : 0 < N) (hl : depth d N ≤ L)
    (hsmall : Nat.card (G ⧸ (π N).ker) ≤ imageBound d N) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P), IsPGroup 2 P ∧ Nat.card P < L ∧
    ∃ q : G →* P, Function.Surjective q ∧
    ∃ (u : Space M d C L r →ₐ[M] A M P) (v : A M P →ₐ[M] Space M d C N r),
      (∀ g, u (π L g) = delta M (q g)) ∧
      (∀ g, v (delta M (q g)) = π N g) ∧
      (∀ i, v (u (singleLetter M d C L r i)) = singleLetter M d C N r i) := by
  let P := G ⧸ (π N).ker
  let q := QuotientGroup.mk' (π N).ker
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hker : q.ker = (π N).ker := QuotientGroup.ker_mk' _
  have he (g t : G) : π N g = π N t ↔ q g = q t := by
    rw [MonoidHom.eq_iff (π N),MonoidHom.eq_iff q,hker]
  have hnl := (le_depth d N).trans hl
  have hl' := hn.trans_le hnl
  have hbig : N*2^(Nat.card P) ≤ L := by
    refine (Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by decide : 0 < 2) hsmall)).trans ?_
    rw [depth] at hl
    omega
  obtain ⟨u,hu,_⟩ := (h.closed hp hn).factor hq he hbig le_rfl (h.span L hl' le_rfl)
  let θ := QuotientGroup.lift (π N).ker (π N) le_rfl
  let v := MonoidAlgebra.lift M _ P θ
  have hv (g : G) : v (delta M (q g)) = π N g := by
    change MonoidAlgebra.lift M _ P θ (delta M (q g)) = _
    simp only [delta,MonoidAlgebra.lift_single,one_smul]
    rfl
  refine ⟨P,inferInstance,inferInstance,hp.to_quotient _,?_,q,hq,u,v,hu,hv,?_⟩
  · rw [depth] at hl
    exact hsmall.trans_lt (by omega)
  obtain ⟨φ,hφ,hπ⟩ := h.lower N L hn hnl le_rfl
  have hu' (g : G) : (v.comp u) (π L g) = expand M φ (π L g) := by
    rw [AlgHom.comp_apply,hu,hv,hπ]
  intro i
  exact (h.ext hl' _ _ hu' _).trans (congrArg (coeR M _) (hφ i))

theorem local_lift (B : Type) [Field B] [Fintype B] [CharP B 2]
    (d : ℕ) (C : Cut) (hb : Fintype.card B = 2^(d+1))
    {N L r : ℕ} (hn : 0 < N) (hl : depth d N ≤ L) (hr : L < 2^r) :
    let K := Laurent B
    ∃ E : IntermediateField K (AlgebraicClosure K),
      ∃ _fin : FiniteDimensional K E, IsGalois K E ∧ IsPGroup 2 Gal(E/K) ∧
      High.Limited (laurentBase B) (E:=E) C ∧
      ∀ (M : Type) [Field M] [Algebra k M] [CharP M 2], (E →+* M) →
        ∃ π : ∀ m, Gal(E/K) →* Space M d C m r, Coherent d C L r π ∧
        ∃ (P : Type) (_ : Group P) (_ : Finite P), IsPGroup 2 P ∧ Nat.card P < L ∧
        ∃ q : Gal(E/K) →* P, Function.Surjective q ∧
        ∃ (u : Space M d C L r →ₐ[M] A M P) (v : A M P →ₐ[M] Space M d C N r),
          (∀ g, u (π L g) = delta M (q g)) ∧
          (∀ g, v (delta M (q g)) = π N g) ∧
          (∀ i, v (u (singleLetter M d C L r i)) = singleLetter M d C N r i) := by
  have hl' := hn.trans_le ((le_depth d N).trans hl)
  obtain ⟨E,hf,hg,hp,hlim,h⟩ := local_periodic B d C hb hl' hr
  refine ⟨E,hf,hg,hp,hlim,?_⟩
  intro M _ _ _ j
  obtain ⟨π,hπ,hσ⟩ := h M j
  exact ⟨π,hπ,hπ.lift_of_small hp hn hl
    (image_card (π N) (hσ N hn ((le_depth d N).trans hl)))⟩

end
end UnitDistance.Ihara.High.Wild
