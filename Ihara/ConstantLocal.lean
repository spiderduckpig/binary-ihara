module

public import Ihara.SeriesGalois
public import Ihara.LaurentPlace
public import Ihara.LocalModel
public import Ihara.ConstantAction
public import Mathlib.FieldTheory.Finite.Extension

@[expose] public section

/-!
# Unramified local models of prescribed degree

The coefficient lifts are isometries for the usual Laurent valuation.
Taking a degree-m extension of the finite residue field thus provides
a cyclic local model of that degree, with explicit action on digits.
-/

namespace Ihara.Laurent
noncomputable section
set_option autoImplicit false
open HahnSeries LaurentSeries Module WithZero

variable {k N : Type} [Field k] [Field N]

theorem coeff_val (f : k →+* N) (x : k⸨X⸩) :
    Valued.v (coefficients f x) = Valued.v x := by
  by_cases hx : x = 0
  · rw [hx,map_zero,map_zero,map_zero]
  have he (d : ℤᵐ⁰) (hd : d ≠ 0) :
      Valued.v (coefficients f x) ≤ d ↔ Valued.v x ≤ d := by
    rw [valuation_le_iff_coeff_lt_log_eq_zero _ hd,valuation_le_iff_coeff_lt_log_eq_zero _ hd]
    simp only [coeff_apply,map_eq_zero_iff _ f.injective]
  exact le_antisymm ((he _ (Valued.v.ne_zero_iff.mpr hx)).mpr le_rfl)
    ((he _ (Valued.v.ne_zero_iff.mpr ((map_ne_zero_iff _ (coefficients f).injective).mpr hx))).mp
      le_rfl)

attribute [local instance] constants finite_constants constants_galois

section
variable (k N) [Algebra k N]

theorem algebra_val (x : k⸨X⸩) :
    Valued.v (algebraMap k⸨X⸩ N⸨X⸩ x) = Valued.v x := coeff_val (algebraMap k N) _

theorem lift_val (g : Gal(N/k)) (x : N⸨X⸩) :
    Valued.v (lift k N g x) = Valued.v x := coeff_val g.toAlgHom.toRingHom _

theorem liftEquiv_val [FiniteDimensional k N] [IsGalois k N] (g : Gal(N/k)) (x : N⸨X⸩) :
    Valued.v (liftEquiv k N g x) = Valued.v x := lift_val k N g x

end

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Fintype k] [CharP k p]
    (m : ℕ) [NeZero m]

abbrev Const := FiniteField.Extension k p m

theorem const_card : Nat.card (Const p k m) = Fintype.card k ^ m := by
  rw [FiniteField.natCard_extension,Nat.card_eq_fintype_card]

def cyclic : Multiplicative (ZMod m) ≃* Gal(Const p k m/k) :=
  (ConstantAction.exponent k (Const p k m) m (const_card p k m)).symm

def unramified : Multiplicative (ZMod m) ≃* Gal((Const p k m)⸨X⸩/k⸨X⸩) :=
  (cyclic p k m).trans (liftEquiv k (Const p k m))

theorem unramified_coeff (g : Multiplicative (ZMod m)) (x : (Const p k m)⸨X⸩) (i : ℤ) :
    (unramified p k m g x).coeff i = cyclic p k m g (x.coeff i) := rfl

theorem unramified_val (g : Multiplicative (ZMod m)) (x : (Const p k m)⸨X⸩) :
    Valued.v (unramified p k m g x) = Valued.v x :=
  lift_val k _ (cyclic p k m g) _

variable {K : Type} (Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    (loc : K →+* k⸨X⸩)

abbrev constantPlace : PlaceData p K Ω (Multiplicative (ZMod m)) :=
  PlaceData.ofFinite p Ω loc (regular p k) (unramified p k m)

def constantModel : (constantPlace p k m Ω loc).Concrete (unramified p k m) :=
  PlaceData.concrete p Ω loc (regular p k) (unramified p k m)

end
end Ihara.Laurent

namespace Ihara.Binary
noncomputable section
set_option autoImplicit false
open LaurentSeries Laurent

attribute [local instance] Laurent.constants Laurent.finite_constants Laurent.constants_galois

variable (k : Type) [Field k] [Fintype k] [CharP k 2]

def quartic : Extension (factor 0) ≃* Gal((Const 2 k 4)⸨X⸩/k⸨X⸩) :=
  Binary.unramified.symm.trans (Laurent.unramified 2 k 4)

theorem quartic_coeff (g : Extension (factor 0)) (x : (Const 2 k 4)⸨X⸩) (i : ℤ) :
    (quartic k g x).coeff i = cyclic 2 k 4 (Binary.unramified.symm g) (x.coeff i) := rfl

theorem quartic_val (g : Extension (factor 0)) (x : (Const 2 k 4)⸨X⸩) :
    Valued.v (quartic k g x) = Valued.v x :=
  unramified_val 2 k 4 (Binary.unramified.symm g) _

variable {K : Type} (Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    (loc : K →+* k⸨X⸩)

abbrev auxiliaryPlace : PlaceData 2 K Ω (Extension (factor 0)) :=
  PlaceData.ofFinite 2 Ω loc (Laurent.regular 2 k) (quartic k)

def auxiliaryModel : (auxiliaryPlace k Ω loc).Concrete (quartic k) :=
  PlaceData.concrete 2 Ω loc (Laurent.regular 2 k) (quartic k)

end
end Ihara.Binary
