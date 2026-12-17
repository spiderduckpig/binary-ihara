module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# A square-zero operator of half rank

If a square-zero operator on a space of dimension at least 2d has kernel
dimension at most d, its kernel is its image. Splitting off preimages gives
coordinates in which one plus the operator is a shear.
-/

namespace Ihara
open Module
noncomputable section
set_option autoImplicit false

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (T : V →ₗ[k] V) (hT : ∀ x, T (T x) = 0)

include hT in
theorem square_zero_lower : finrank k V ≤ 2 * finrank k T.ker := by
  have h : T.range ≤ T.ker := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (hT x)
  have := T.finrank_range_add_finrank_ker
  have := Submodule.finrank_mono h
  omega

include hT in
theorem square_zero_coordinates {d : ℕ} (hV : 2*d ≤ finrank k V)
    (hk : finrank k T.ker ≤ d) :
    ∃ e : V ≃ₗ[k] ((Fin d → k) × (Fin d → k)),
      ∀ x, e (x + T x) = ((e x).1,(e x).2 + (e x).1) := by
  have h : T.range ≤ T.ker := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (hT x)
  have := T.finrank_range_add_finrank_ker
  have := Submodule.finrank_mono h
  have hr : T.range = T.ker := Submodule.eq_of_le_of_finrank_eq h (by omega)
  let e : (Fin d → k) ≃ₗ[k] T.ker := LinearEquiv.ofFinrankEq _ _
    (by simp [finrank_pi_fintype]; omega)
  let t : V →ₗ[k] T.ker := T.codRestrict T.ker (fun x => LinearMap.mem_ker.mpr (hT x))
  have ht : Function.Surjective t := by
    intro y
    obtain ⟨x,hx⟩ := show y.val ∈ T.range from hr.symm ▸ y.property
    exact ⟨x,Subtype.ext hx⟩
  obtain ⟨s,hs⟩ := t.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ht)
  have hsec (a : T.ker) : T (s a) = a.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs a)
  let u := Fin d → k
  let f : u × u →ₗ[k] V :=
    (s.comp e.toLinearMap).comp (LinearMap.fst _ _ _) +
      (T.ker.subtype.comp e.toLinearMap).comp (LinearMap.snd _ _ _)
  have hf (a b : u) : f (a,b) = s (e a) + (e b).val := rfl
  have htf (a b : u) : T (f (a,b)) = (e a).val := by
    rw [hf,map_add,hsec,LinearMap.mem_ker.mp (e b).property,add_zero]
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨a,b⟩ ⟨c,r⟩ he
      have h1 := congrArg T he
      rw [htf,htf] at h1
      obtain rfl := e.injective (Subtype.ext h1)
      rw [hf,hf] at he
      exact Prod.ext rfl (e.injective (Subtype.ext (add_left_cancel he)))
    · intro v
      let a : T.ker := t v
      have hv : v - s a ∈ T.ker := by
        rw [LinearMap.mem_ker,map_sub,hsec]
        exact sub_self (T v)
      refine ⟨(e.symm a,e.symm ⟨v-s a,hv⟩),?_⟩
      rw [hf,e.apply_symm_apply,e.apply_symm_apply]
      change s a + (v - s a) = v
      rw [add_comm,sub_add_cancel]
  let E := LinearEquiv.ofBijective f hb
  refine ⟨E.symm,?_⟩
  intro v
  obtain ⟨⟨a,b⟩,rfl⟩ := E.surjective v
  rw [E.symm_apply_apply,LinearEquiv.symm_apply_eq]
  change f (a,b) + T (f (a,b)) = f (a,b+a)
  rw [htf,hf,hf,map_add,Submodule.coe_add,add_assoc]

end
end Ihara
