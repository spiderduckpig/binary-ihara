module

public import Ihara.Layers
public import Ihara.Interpolate

@[expose] public section

/-!
# Integral power coordinates for every prime step

Interpolate the orbit of an element over the p translates of the given
primitive. The resulting polynomial has degree below p. Its coefficients
are invariant under the old subgroup and inherit integrality over O.
-/

namespace Ihara.Cover
noncomputable section
set_option autoImplicit false

open asClosure Polynomial

variable {p : ℕ} {O K Ω : Type} [CommRing O] [Field K] [Field Ω]
    [Algebra O K] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω]
    [Fact p.Prime] [CharP Ω p] [IsSepClosed Ω] [IsGalois K Ω]
    {I : Type} {P : I → Type} [∀ i, Group (P i)]
    {A : Places (GroupOfCover p O K Ω) P}
    (C : Cover A p) (H : Subgroup C.G) (χ : H →* Multiplicative (ZMod p))

def pullChar : H.comap C.actionMap →* Multiplicative (ZMod p) :=
  χ.comp (C.actionMap.subgroupComap H)

theorem pull_onto (ho : Function.Surjective χ) : Function.Surjective (C.pullChar H χ) :=
  ho.comp (C.actionMap.subgroupComap_surjective H C.action_surj)

theorem same_image (s t : H.comap C.actionMap) (h : C.pullChar H χ s = C.pullChar H χ t)
    {x : Ω} (hx : x ∈ subfield C (nextSubgroup H χ)) : s.val x = t.val x := by
  have he : C.pullChar H χ (t⁻¹*s) = 1 := by rw [map_mul,map_inv,h,inv_mul_cancel]
  have hm : C.actionMap (t.val⁻¹ * s.val) ∈ nextSubgroup H χ :=
    (next_mem H χ _ (t⁻¹*s).property).mpr he
  have ha := (C.fixed_iff _ x).mp hx (t.val⁻¹ * s.val) hm
  exact t.val.symm_apply_eq.mp ha

variable {C H χ} {x z : Ω}

namespace Primitive

theorem orbit (hz : C.Primitive H χ z) (ho : Function.Surjective χ) :
    ∃ s : ZMod p → H.comap C.actionMap, (∀ i, C.pullChar H χ (s i) = Multiplicative.ofAdd i) ∧
      ∀ i, (s i).val z = z + ZMod.castHom (m := p) dvd_rfl Ω i := by
  choose s hs using fun i => C.pull_onto H χ ho (Multiplicative.ofAdd i)
  refine ⟨s,hs,fun i => ?_⟩
  have h := hz.action (s i).val (s i).property
  change (s i).val z - z = ZMod.castHom (m := p) dvd_rfl Ω (C.pullChar H χ (s i)).toAdd at h
  rw [hs] at h
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp h

theorem polynomial (hz : C.Primitive H χ z) (ho : Function.Surjective χ)
    (hx : x ∈ subfield C (nextSubgroup H χ)) :
    ∃ f : Ω[X], f.natDegree < p ∧ f.eval z = x ∧
      (∀ n, f.coeff n ∈ subfield C H) ∧ (IsIntegral O x → ∀ n, IsIntegral O (f.coeff n)) := by
  obtain ⟨s,hs,ha⟩ := hz.orbit ho
  let a := fun i => (s i).val z
  let b := fun i => (s i).val x
  refine ⟨Interpolate.formula a b,Interpolate.degree_lt a b,?_,?_,?_⟩
  · have h := Interpolate.evaluate a b z ha 0
    have he : a 0 = z := by rw [show a 0 = _ from ha 0,map_zero,add_zero]
    rw [he] at h
    have hb : b 0 = x := C.same_image H χ (s 0) 1 (by rw [hs,map_one]; rfl) hx
    exact h.trans hb
  · intro n
    apply (C.fixed_iff H _).mpr
    intro σ hσ
    let g : H.comap C.actionMap := ⟨σ,hσ⟩
    let t := (C.pullChar H χ g).toAdd
    have he (i : ZMod p) : C.pullChar H χ (g * s i) = C.pullChar H χ (s (t+i)) := by
      rw [map_mul,hs,hs]
      rfl
    have hi := Interpolate.invariant a b σ.toAlgHom.toRingHom t
      (fun i => C.same_image H χ (g * s i) (s (t+i)) (he i) hz.mem)
      (fun i => C.same_image H χ (g * s i) (s (t+i)) (he i) hx)
    have hh := congrArg (fun f : Ω[X] => f.coeff n) hi
    simp only [coeff_map] at hh
    exact hh
  · intro h n
    exact Interpolate.integral O a b
      (fun i => IsIntegral.map ((s i).val.restrictScalars O).toAlgHom hz.integral)
      (fun i => IsIntegral.map ((s i).val.restrictScalars O).toAlgHom h) n

theorem polynomial_unique (hz : C.Primitive H χ z) (ho : Function.Surjective χ)
    {f g : Ω[X]} (hf : f.natDegree < p) (hg : g.natDegree < p)
    (af : ∀ n, f.coeff n ∈ subfield C H) (ag : ∀ n, g.coeff n ∈ subfield C H)
    (he : f.eval z = g.eval z) : f = g := by
  obtain ⟨s,_,ha⟩ := hz.orbit ho
  have hi : Function.Injective (fun i => (s i).val z) := by
    intro i j h
    simp only [ha] at h
    exact (ZMod.castHom (m := p) dvd_rfl Ω).injective (add_left_cancel h)
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq f g hi
  · intro i
    let σ := (s i).val.toAlgHom.toRingHom
    have hfix (u : Ω[X]) (hu : ∀ n, u.coeff n ∈ subfield C H) : u.map σ = u := by
      ext n
      rw [coeff_map]
      exact (C.fixed_iff H _).mp (hu n) (s i).val (s i).property
    change f.eval (σ z) = g.eval (σ z)
    calc
      _ = σ (f.eval z) := by simpa only [hfix f af] using (eval_map_apply (p := f) σ z)
      _ = σ (g.eval z) := congrArg σ he
      _ = _ := by simpa only [hfix g ag] using (eval_map_apply (p := g) σ z).symm
  · rw [ZMod.card]
    exact max_lt hf hg

end Primitive
end
end Ihara.Cover
