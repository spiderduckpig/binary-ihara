module

public import Ihara.Lift
public import Mathlib.LinearAlgebra.Prod

@[expose] public section

/-!
# The scalar index bound from principal parts

The spaces of global functions and principal parts may be infinite dimensional.
Only the obstruction space and the unramified conditions enter the finite
dimension count. The obstruction dimension cancels.
-/

namespace Ihara

open Module LinearMap
noncomputable section
set_option autoImplicit false

variable {k A B V Q : Type} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup V] [Module k V]
    [AddCommGroup Q] [Module k Q]

theorem Matching.of_space {m c : ℕ} {f : A →ₗ[k] B} {b : Params k m →ₗ[k] B}
    [FiniteDimensional k V] (x : V →ₗ[k] A) (y : V →ₗ[k] Params k m)
    (h : m ≤ finrank k V + c) (he : ∀ w, f (x w) = b (y w))
    (hi : ∀ w, x w = 0 → y w = 0 → w = 0) : Nonempty (Matching f b c) := by
  let e : Params k (finrank k V) ≃ₗ[k] V := LinearEquiv.ofFinrankEq _ _ (by simp)
  refine ⟨⟨finrank k V,h,x.comp e.toLinearMap,y.comp e.toLinearMap,fun w => he (e w),?_⟩⟩
  intro w h₁ h₂
  exact e.injective ((hi _ h₁ h₂).trans (map_zero e).symm)

/-- First impose the obstruction equation, then the residual local conditions. -/
theorem matching_by_two_tests [FiniteDimensional k V] [FiniteDimensional k Q]
    {m c : ℕ} {f : A →ₗ[k] B} {b : Params k m →ₗ[k] B}
    (x : V →ₗ[k] A) (y : V →ₗ[k] Params k m) (q : V →ₗ[k] Q)
    (R : Submodule k B) [FiniteDimensional k R]
    (hd : m + finrank k Q + finrank k R ≤ finrank k V + c)
    (he : ∀ w, q w = 0 → f (x w) - b (y w) ∈ R)
    (hi : ∀ w, q w = 0 → x w = 0 → y w = 0 → w = 0) :
    Nonempty (Matching f b c) := by
  let u := f.comp x - b.comp y
  let S := q.ker ⊓ u.ker
  have hr : q.ker.map u ≤ R := by
    rintro _ ⟨w,hw,rfl⟩
    exact he w (mem_ker.mp hw)
  have hs : m ≤ finrank k S + c := by
    have h₁ := q.finrank_range_add_finrank_ker
    have h₂ := rank_restrict q.ker u
    have h₃ := Submodule.finrank_mono hr
    have h₄ := q.range.finrank_le
    unfold S
    omega
  refine Matching.of_space (x.comp S.subtype) (y.comp S.subtype) hs ?_ ?_
  · intro w
    exact sub_eq_zero.mp (show f (x w.val) - b (y w.val) = 0 from mem_ker.mp w.property.2)
  · intro w hx hy
    exact Subtype.ext (hi w.val (mem_ker.mp w.property.1) hx hy)

theorem section_on_range (r : A →ₗ[k] B) :
    ∃ s : B →ₗ[k] A, ∀ x ∈ r.range, r (s x) = x := by
  obtain ⟨g,hg⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨s,hs⟩ := g.exists_extend
  refine ⟨s,fun x hx => ?_⟩
  let a : r.range := ⟨x,hx⟩
  have he : s x = g a := LinearMap.congr_fun hs a
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hg a)

variable {O W : Type} [AddCommGroup O] [Module k O] [AddCommGroup W] [Module k W]

/-- Let O be global functions, W principal parts, Q the obstruction space,
A global characters and B local characters including marked points.
The maps L and D are Artin–Schreier on O and W. The subspace R contains
the unramified lines at the poles and all the marked point conditions. -/
theorem Loss.of_principal_parts [FiniteDimensional k Q]
    {c : ℕ} (f : A →ₗ[k] B)
    (r : O →ₗ[k] W) (π : W →ₗ[k] Q) (hp : Function.Surjective π) (hex : r.range = π.ker)
    (L : O →ₗ[k] O) (D : W →ₗ[k] W) (hinj : Function.Injective D)
    (hd : ∀ z, r (L z) = D (r z))
    (α : O →ₗ[k] A) (ha : α.ker ≤ L.range)
    (u : k →ₗ[k] O) (hu : ∀ a, r (u a) = 0) (hi : Function.Injective (α.comp u))
    (σ : B →ₗ[k] W) (R : Submodule k B) [FiniteDimensional k R]
    (hr : finrank k R ≤ c+1)
    (compat : ∀ z b w, r z = σ b + D w → f (α z) - b ∈ R) :
    Loss c f := by
  obtain ⟨s,hs⟩ := section_on_range r
  obtain ⟨t,ht⟩ := π.exists_rightInverse_of_surjective (range_eq_top.mpr hp)
  have hπ (q : Q) : π (t q) = q := LinearMap.congr_fun ht q
  intro m b
  let V := Params k m × Q × k
  let y : V →ₗ[k] Params k m := LinearMap.fst k _ _
  let q : V →ₗ[k] Q := (LinearMap.fst k _ _).comp (LinearMap.snd k _ _)
  let a : V →ₗ[k] k := (LinearMap.snd k _ _).comp (LinearMap.snd k _ _)
  let w := (σ.comp (b.comp y)) + D.comp (t.comp q)
  let z := (s.comp w) + (u.comp a)
  have lift_part (v : V) (hv : (π.comp w) v = 0) : r (z v) = w v := by
    have hw : w v ∈ r.range := hex.symm ▸ (show w v ∈ π.ker from mem_ker.mpr hv)
    change r (s (w v) + u (a v)) = w v
    rw [map_add,hu,add_zero,hs _ hw]
  refine matching_by_two_tests (α.comp z) y (π.comp w) R ?_ ?_ ?_
  · simp only [V,finrank_prod,dim_params,finrank_self]
    omega
  · intro v hv
    exact compat (z v) (b (y v)) (t (q v)) (lift_part v hv)
  · intro v hv hz hy
    obtain ⟨x,hx⟩ := ha (show z v ∈ α.ker from mem_ker.mpr hz)
    have hw : w v = D (t (q v)) := by
      change σ (b (y v)) + D (t (q v)) = _
      rw [hy,map_zero,map_zero,zero_add]
    have he : r x = t (q v) :=
      hinj (by rw [← hd,hx,lift_part v hv,hw])
    have hq : q v = 0 := by
      rw [← hπ (q v),← he]
      exact mem_ker.mp (show r x ∈ π.ker from hex ▸ (show r x ∈ r.range from ⟨x,rfl⟩))
    have hz' : z v = u (a v) := by
      change s (w v) + u (a v) = _
      rw [hw,hq,map_zero,map_zero,map_zero,zero_add]
    have ha' : a v = 0 := by
      apply hi
      rw [map_zero]
      change α (u (a v)) = 0
      rwa [← hz']
    exact Prod.ext hy (Prod.ext hq ha')

end
end Ihara
