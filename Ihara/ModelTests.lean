module

public import Ihara.ModelTuples

@[expose] public section

/-!
# Testing invariant conditions on the two lifts over each branch

A valuation ring preserved by the local action gives such a condition.
Both lifts are tested, even if they lie in different local orbits.
-/

namespace Ihara.Cover
noncomputable section
set_option autoImplicit false
open Tuples

variable {O K Ω : Type} [CommRing O] [Field K] [Field Ω]
    [Algebra O K] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω]
    [IsSepClosed Ω] [IsGalois K Ω]
    {I : Type} {P : I → Type} [∀ i, Group (P i)]

section
variable {p : ℕ} [Fact p.Prime] [CharP Ω p]
    {D : ∀ i, PlaceData p K Ω (P i)} (C : Cover (PlaceData.places O D) p)
    (H : Subgroup C.G) (i : I)
    {E : Type} [Field E] [Algebra (D i).F E] {a : P i ≃* Gal(E/(D i).F)}
    (M : PlaceData.Concrete (D i) a)
    (W : E → Prop) (hw : ∀ (u : P i) (x : E), W x → W (a u x))

theorem test_branches (V : C.G ⧸ H → Prop)
    (hv : ∀ u : P i, ∀ x, V x → V (C.f i u • x)) :
    (∀ x, V x) ↔ ∀ j, V (point (C.localMap i) (C.G ⧸ H) j) := by
  refine ⟨fun h _ => h _,fun h x => ?_⟩
  obtain ⟨σ,hσ⟩ := covers (C.localMap i) (C.G ⧸ H) x
  exact hσ ▸ (show V (C.localMap i σ • point (C.localMap i) (C.G ⧸ H)
    (branch (C.localMap i) (C.G ⧸ H) x)) from hv ((D i).e σ) _ (h _))

include hw

theorem model_test (t : C.tuples H i) :
    (∀ q, W (C.modelValue H i M q t)) ↔ ∀ j, W (C.modelProduct H i M t j).val := by
  apply C.test_branches H i (fun q => W (C.modelValue H i M q t))
  intro u q h
  rw [← C.modelValue_action]
  exact hw _ _ h

theorem model_test_over {J : Subgroup C.G} (h : J ≤ H) (t : C.tuples J i) :
    (∀ y, W (C.modelValue J i M y t)) ↔
    ∀ j, ∀ y, Cosets.project h y = point (C.localMap i) (C.G ⧸ H) j →
      W (C.modelValue J i M y t) := by
  let V (q : C.G ⧸ H) := ∀ y, Cosets.project h y = q → W (C.modelValue J i M y t)
  have hv : ∀ u : P i, ∀ x, V x → V (C.f i u • x) := by
    intro u x hx y hy
    have hy' : Cosets.project h ((C.f i u)⁻¹ • y) = x := by
      rw [Cosets.project_smul,hy,inv_smul_smul]
    have hm := hw u _ (hx _ hy')
    rwa [C.modelValue_action,smul_inv_smul] at hm
  exact (show (∀ y, W (C.modelValue J i M y t)) ↔ ∀ x, V x from
    ⟨fun h _ y _ => h y,fun h y => h _ y rfl⟩).trans (C.test_branches H i V hv)

end

namespace Primitive
variable [CharP Ω 2]
    {D : ∀ i, PlaceData 2 K Ω (P i)} {C : Cover (PlaceData.places O D) 2}
    {H : Subgroup C.G} {χ : H →* Multiplicative (ZMod 2)} (i : I)
    {E : Type} [Field E] [Algebra (D i).F E] {a : P i ≃* Gal(E/(D i).F)}
    (M : PlaceData.Concrete (D i) a)
    {z : Ω} (hz : C.Primitive H χ z) (ho : Function.Surjective χ)

theorem modelValue_step (u v : C.tuples H i) (y : C.G ⧸ nextSubgroup H χ) :
    C.modelValue _ i M y (hz.tupleEquiv i ho (u,v)) =
      C.modelValue H i M (Cosets.project (next_le H χ) y) u +
      C.modelValue H i M (Cosets.project (next_le H χ) y) v *
        C.modelValue _ i M y (hz.localValue i) := by
  apply (show Function.Injective M.emb from M.emb.injective)
  simp only [map_add M.emb,map_mul M.emb,C.modelValue_emb,tupleEquiv_apply]

theorem modelRoot_value (q : C.G ⧸ H) :
    C.modelValue _ i M (C.liftPoint H χ q) (hz.localValue i) = hz.modelRoot i M q := rfl

theorem modelRoot_shifted (q : C.G ⧸ H) (s : H) (hs : χ s = Multiplicative.ofAdd 1) :
    C.modelValue (nextSubgroup H χ) i M (QuotientGroup.mk (q.out * s.val)) (hz.localValue i)
      = hz.modelRoot i M q + 1 := by
  apply (show Function.Injective M.emb from M.emb.injective)
  rw [← hz.modelRoot_value i M,map_add,map_one,C.modelValue_emb,C.modelValue_emb]
  exact hz.shifted i s hs q.out

private theorem testPair {X Y Z : Type} (p : Y → X) (q : X) (s t : Y)
    (hs : p s = q) (ht : p t = q) (hp : ∀ y, p y = q → y = s ∨ y = t)
    (f : Y → Z) (x y : Z) (hx : f s = x) (hy : f t = y) (W : Z → Prop) :
    (∀ u, p u = q → W (f u)) ↔ W x ∧ W y := by
  subst x y
  exact ⟨fun h => ⟨h _ hs,h _ ht⟩,fun h u hu =>
    (hp u hu).elim (fun he => he.symm ▸ h.1) (fun he => he.symm ▸ h.2)⟩

theorem two_tests (W : E → Prop) (u v : C.tuples H i) (q : C.G ⧸ H) :
    (∀ y, Cosets.project (next_le H χ) y = q →
      W (C.modelValue _ i M y (hz.tupleEquiv i ho (u,v)))) ↔
    W (C.modelValue H i M q u + C.modelValue H i M q v * hz.modelRoot i M q) ∧
    W (C.modelValue H i M q u + C.modelValue H i M q v * (hz.modelRoot i M q + 1)) := by
  let s := (ho (Multiplicative.ofAdd 1)).choose
  have hs : χ s = Multiplicative.ofAdd 1 := (ho _).choose_spec
  let y : C.G ⧸ nextSubgroup H χ := QuotientGroup.mk (q.out * s.val)
  have hy : Cosets.project (next_le H χ) y = q :=
    (Cosets.project_right _ _ s).trans (QuotientGroup.out_eq' q)
  let F (r : C.G ⧸ H) (x : E) := C.modelValue H i M r u + C.modelValue H i M r v * x
  refine testPair (Cosets.project (next_le H χ)) q (C.liftPoint H χ q) y
    (C.project_liftPoint H χ q) hy (fun w hw =>
      Cosets.two χ s hs q.out w (hw.trans (QuotientGroup.out_eq' q).symm))
    (fun w => C.modelValue _ i M w (hz.tupleEquiv i ho (u,v)))
    (F q (hz.modelRoot i M q)) (F q (hz.modelRoot i M q + 1)) ?_ ?_ W
  · exact (hz.modelValue_step i M ho u v _).trans
      (congrArg₂ F (C.project_liftPoint H χ q) (hz.modelRoot_value i M q))
  · exact (hz.modelValue_step i M ho u v y).trans
      (congrArg₂ F hy (hz.modelRoot_shifted i M q s hs))

theorem step_test (W : E → Prop) (hw : ∀ (u : P i) (x : E), W x → W (a u x))
    (u v : C.tuples H i) :
    (∀ y, W (C.modelValue _ i M y (hz.tupleEquiv i ho (u,v)))) ↔
    ∀ j, let q := point (C.localMap i) (C.G ⧸ H) j
         let x := (C.modelProduct H i M u j).val
         let y := (C.modelProduct H i M v j).val
         W (x + y * hz.modelRoot i M q) ∧ W (x + y * (hz.modelRoot i M q + 1)) :=
  (C.model_test_over H i M W hw (next_le H χ) _).trans
    (forall_congr' fun _ => hz.two_tests i M ho W u v _)

end Primitive
end
end Ihara.Cover
