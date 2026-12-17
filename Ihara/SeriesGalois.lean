module

public import Ihara.SeriesConstants

@[expose] public section

/-!
# The Galois group of a constant extension of series fields

All automorphisms act coefficientwise. This follows by comparing the
number of coefficient automorphisms with the extension degree.
-/

namespace Ihara.Laurent
noncomputable section
set_option autoImplicit false
open HahnSeries LaurentSeries Module

variable (k N : Type) [Field k] [Field N] [Algebra k N]
attribute [local instance] constants

def lift (g : Gal(N/k)) : Gal(N⸨X⸩/k⸨X⸩) where
  toFun := coefficients g.toAlgHom.toRingHom
  invFun := coefficients g.symm.toAlgHom.toRingHom
  left_inv x := by ext i; exact g.symm_apply_apply _
  right_inv x := by ext i; exact g.apply_symm_apply _
  map_mul' := map_mul _
  map_add' := map_add _
  commutes' x := by
    ext i
    exact g.commutes _

theorem lift_coeff (g : Gal(N/k)) (x : N⸨X⸩) (i : ℤ) :
    (lift k N g x).coeff i = g (x.coeff i) := rfl

theorem lift_single (g : Gal(N/k)) (n : ℤ) (a : N) :
    lift k N g (single n a) = single n (g a) :=
  coeff_single g.toAlgHom.toRingHom _ _

theorem lift_order (g : Gal(N/k)) (x : N⸨X⸩) :
    (lift k N g x).order = x.order :=
  coeff_order g.toAlgHom.toRingHom _

def liftHom : Gal(N/k) →* Gal(N⸨X⸩/k⸨X⸩) where
  toFun := lift k N
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

theorem lift_injective : Function.Injective (liftHom k N) := by
  intro g h he
  apply AlgEquiv.ext
  intro a
  have he' := congrArg (fun t : Gal(N⸨X⸩/k⸨X⸩) => (t (single 0 a)).coeff 0) he
  change g ((single (0 : ℤ) a).coeff 0) = h ((single (0 : ℤ) a).coeff 0) at he'
  rwa [coeff_single_same] at he'

variable [FiniteDimensional k N] [IsGalois k N]

theorem constants_aut_card :
    Nat.card Gal(N⸨X⸩/k⸨X⸩) = finrank k⸨X⸩ N⸨X⸩ := by
  have := finite_constants k N
  apply le_antisymm
  · rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  · rw [constants_degree,← IsGalois.card_aut_eq_finrank]
    exact Nat.card_le_card_of_injective (liftHom k N) (lift_injective k N)

theorem constants_galois : IsGalois k⸨X⸩ N⸨X⸩ := by
  have := finite_constants k N
  exact IsGalois.of_card_aut_eq_finrank _ _ (constants_aut_card k N)

def liftEquiv : Gal(N/k) ≃* Gal(N⸨X⸩/k⸨X⸩) := by
  have := finite_constants k N
  refine MulEquiv.ofBijective (liftHom k N)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨lift_injective k N,?_⟩)
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,constants_aut_card,
    constants_degree,IsGalois.card_aut_eq_finrank]

theorem liftEquiv_coeff (g : Gal(N/k)) (x : N⸨X⸩) (i : ℤ) :
    (liftEquiv k N g x).coeff i = g (x.coeff i) := rfl

theorem liftEquiv_order (g : Gal(N/k)) (x : N⸨X⸩) :
    (liftEquiv k N g x).order = x.order := lift_order k N g x

end
end Ihara.Laurent
