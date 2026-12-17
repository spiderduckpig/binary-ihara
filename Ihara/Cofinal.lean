module

public import Ihara.Generated
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
# Finite trace-one quotients are cofinal

Compactness reduces any locally constant two-cochain to finitely many
coordinates. Enlarge their union of orbits and use the image of its
permutation action. This gives the trace sums needed for scalar lifting.
-/

namespace Ihara.Resolution

open Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {k Γ R : Type} [Field k] [Group Γ] [TopologicalSpace Γ] [CommRing R]
    (E : Resolution k Γ R)

def Faithful : Prop := ∀ x y, (∀ a, E.act x a = E.act y a) → x = y

theorem finite_coordinates [CompactSpace Γ] (hf : E.Faithful)
    {d : Γ × Γ → k} (hd : IsLocallyConstant d) :
    ∃ s : Finset R, ∀ x y u v : Γ,
      (∀ a ∈ s, E.act x a = E.act u a) → (∀ a ∈ s, E.act y a = E.act v a) →
      d (x,y) = d (u,v) := by
  let X := (Γ × Γ) × (Γ × Γ)
  let U (a : R) : Set X := {z | d z.1 = d z.2 ∨
    E.act z.1.1 a ≠ E.act z.2.1 a ∨ E.act z.1.2 a ≠ E.act z.2.2 a}
  have ho (a : R) : IsOpen (U a) := by
    let F : Γ × Γ → k × R × R := fun p => (d p,E.act p.1 a,E.act p.2 a)
    have hl : IsLocallyConstant F :=
      hd.prodMk (((E.smooth a).comp_continuous continuous_fst).prodMk
        ((E.smooth a).comp_continuous continuous_snd))
    have hl' : IsLocallyConstant (fun z : X => (F z.1,F z.2)) :=
      (hl.comp_continuous continuous_fst).prodMk (hl.comp_continuous continuous_snd)
    exact hl' {u | u.1.1 = u.2.1 ∨ u.1.2.1 ≠ u.2.2.1 ∨ u.1.2.2 ≠ u.2.2.2}
  have hc : (Set.univ : Set X) ⊆ ⋃ a, U a := by
    intro z _
    by_contra hn
    have he (a : R) : z ∉ U a := fun h => hn (Set.mem_iUnion.mpr ⟨a,h⟩)
    have hx := hf z.1.1 z.2.1 (fun a => Classical.byContradiction fun h => he a (.inr (.inl h)))
    have hy := hf z.1.2 z.2.2 (fun a => Classical.byContradiction fun h => he a (.inr (.inr h)))
    exact he 0 (.inl (congrArg d (Prod.ext hx hy)))
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨s,fun x y u v h₁ h₂ => ?_⟩
  obtain ⟨a,ha,h⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ ((x,y),(u,v))))
  exact h.elim id (fun hw => hw.elim (fun e => (e (h₁ a ha)).elim)
    (fun e => (e (h₂ a ha)).elim))

variable (s : Set R)

def permute : Γ →* Equiv.Perm (E.saturated s) where
  toFun x :=
    { toFun := fun a => ⟨E.act x a.val,E.saturated_stable a.property x⟩
      invFun := fun a => ⟨E.act x⁻¹ a.val,E.saturated_stable a.property x⁻¹⟩
      left_inv := fun a => Subtype.ext (by
        change E.act x⁻¹ (E.act x a.val) = a.val
        rw [← E.mul,inv_mul_cancel,E.identity])
      right_inv := fun a => Subtype.ext (by
        change E.act x (E.act x⁻¹ a.val) = a.val
        rw [← E.mul,mul_inv_cancel,E.identity]) }
  map_one' := Equiv.ext (fun a => Subtype.ext (E.identity a.val))
  map_mul' x y := Equiv.ext (fun a => Subtype.ext (E.mul x y a.val))

abbrev imageGroup := (E.permute s).range

def project : Γ →* E.imageGroup s := (E.permute s).rangeRestrict

theorem project_lc [CompactSpace Γ] (hs : s.Finite) : IsLocallyConstant (E.project s) := by
  letI : Fintype (E.saturated s) := (E.saturated_finite hs).fintype
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hh : ∀ᶠ y in 𝓝 x, ∀ a : E.saturated s, E.act y a.val = E.act x a.val :=
    Filter.eventually_all.mpr fun a => (E.smooth a.val).eventually_eq _
  exact hh.mono (fun y hy => Subtype.ext (Equiv.ext (fun a => Subtype.ext (hy a))))

theorem project_eq {x y : Γ} (h : E.project s x = E.project s y) {a : R} (ha : a ∈ s) :
    E.act x a = E.act y a := by
  have h' : a ∈ E.saturated s := E.identity a ▸ E.saturated_mem ha 1
  exact congrArg (fun g : E.imageGroup s => (g.val ⟨a,h'⟩).val) h

theorem project_separates (hs : E.Detects s) : E.Separates (E.project s) := by
  intro i hi
  obtain ⟨x,hx⟩ := (E.permute s).rangeRestrict_surjective i
  have he : ∃ a ∈ E.saturated s, IsUnit (E.act x a - a) := by
    by_contra! hn
    apply hi
    rw [← hx]
    exact Subtype.ext (Equiv.ext (fun a => Subtype.ext (E.saturated_detects hs x hn _ a.property)))
  obtain ⟨a,ha,h⟩ := he
  let v := fun g : E.imageGroup s => (g.val ⟨a,ha⟩).val
  refine ⟨v,fun _ _ => rfl,?_⟩
  rw [← hx]
  exact h

variable [CompactSpace Γ]

theorem finiteTraces_of_detection {O : Type} [CommRing O] (j : O →+* R)
    (hj : ∀ x a, E.act x (j a) = j a)
    (full : ∀ z, (∀ x, E.act x z = z) → ∃ a, j a = z)
    (hinj : Function.Injective j) (hint : j.IsIntegral)
    (hdet : ∀ u : Finset R, ∃ t : Set R, t.Finite ∧ E.Detects t ∧ ∀ z ∈ u, z ∈ t)
    (hf : E.Faithful) : E.FiniteTraces := by
  classical
  intro d hd
  obtain ⟨u,hu⟩ := E.finite_coordinates hf hd
  obtain ⟨t,ht,hsep,hs⟩ := hdet u
  letI : Fintype (E.saturated t) := (E.saturated_finite ht).fintype
  letI : Fintype (E.imageGroup t) := Fintype.ofFinite _
  obtain ⟨w,hw⟩ := E.weights_of_separates (E.project t) j hj full hinj hint
    (E.project_separates t hsep)
  have hp : Function.Surjective (E.project t) := (E.permute t).rangeRestrict_surjective
  obtain ⟨l,hl⟩ := hp.hasRightInverse
  let T : E.Stage :=
    { G := E.imageGroup t
      π := E.project t
      w := w
      onto := hp
      lc := E.project_lc t ht
      weights := hw }
  refine ⟨T,fun x y => d (l x,l y),fun x y => ?_⟩
  exact hu x y (l (E.project t x)) (l (E.project t y))
    (fun a ha => E.project_eq t (hl _).symm (hs _ ha))
    (fun a ha => E.project_eq t (hl _).symm (hs _ ha))

theorem finiteTraces {O : Type} [CommRing O] (j : O →+* R)
    (hj : ∀ x a, E.act x (j a) = j a)
    (full : ∀ z, (∀ x, E.act x z = z) → ∃ a, j a = z)
    (hinj : Function.Injective j) (hint : j.IsIntegral)
    (hg : E.Generated) (hf : E.Faithful) : E.FiniteTraces :=
  E.finiteTraces_of_detection j hj full hinj hint (E.finite_detects hg) hf

end
end Ihara.Resolution
