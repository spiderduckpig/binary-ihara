module

public import UnitDistance.BinaryTower.TransportBreak

@[expose] public section

/-!
# The Frobenius exponent of the full local Galois group

Take a Laurent series field over a binary residue field B and a Galois extension
containing the Laurent series field over the finite extension U. Every residue
translation of a simple-pole additive root has a lift fixing U. There is also
an automorphism lifting the arithmetic Frobenius of U/B. We use the entire
Galois group here, so neither a quadratic base change nor a descent of
kernels is required.
-/

namespace UnitDistance.Ihara.Wild
open UnitDistance.BinaryTower
open Slope Slope.Coordinates Slope.Coordinates.Place
open FiniteField
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

set_option warn.classDefReducibility false in
attribute [local instance] Slope.Coordinates.Place.inclusion

variable {B U E : Type} [Field B] [Field U] [Fintype B] [Fintype U] [Algebra B U]
    [Field E] [Algebra (Laurent B) E] {f l : ℕ}
local notation "G" => Gal(E/Laurent B)

private theorem restrict_constants (j : U →+* E) (hb : Fintype.card B = 2^f) (g : G) :
    ∃ a : Gal(U/B), ∀ x, g (j x) = j (a x) := by
  have h (x : U) : ∃ y : U, j y = g (j x) := by
    apply Ramification.Compare.Transport.field_range j
    rw [← map_pow,← map_pow,pow_card]
  choose p hp using h
  let ψ : U →ₐ[B] U :=
    { toFun := p
      map_one' := j.injective (by rw [hp,map_one,map_one])
      map_zero' := j.injective (by rw [hp,map_zero,map_zero])
      map_add' a b := j.injective (by simp only [hp,map_add])
      map_mul' a b := j.injective (by simp only [hp,map_mul])
      commutes' x := j.injective (by
        rw [hp]
        apply Ramification.Compare.Transport.fixed_roots (const B) hb g
        rw [← map_pow,← map_pow,← hb,pow_card]) }
  exact ⟨AlgEquiv.ofBijective ψ (Finite.injective_iff_bijective.mp ψ.injective),
    fun x => (hp x).symm⟩

/-- The exponent is normalized as a natural number in the least residue range. -/
structure FrobeniusData (B U E : Type) [Field B] [Field U] [Field E]
    [Algebra (Laurent B) E] (j : U →+* E) (f l : ℕ) (n : Gal(E/Laurent B) → ℕ) : Prop where
  one : n 1 = 0
  add : ∀ g h, n (g*h) ≡ n g + n h [MOD l]
  conj : ∀ σ g, n (σ*g*σ⁻¹) = n g
  act : ∀ g (z : E), z^(2^(f*l)) = z → g z = z^(2^(f*n g))
  fixed : ∀ g, (∀ x, g (j x) = j x) → n g = 0
  step : ∃ g, n g = 1

theorem exponents [IsGalois (Laurent B) E] (i : Laurent U →ₐ[Laurent B] E)
    (hb : Fintype.card B = 2^f) (hu : Fintype.card U = 2^(f*l)) (hl : 1 < l) :
    ∃ n, FrobeniusData B U E (i.toRingHom.comp (const U)) f l n := by
  let j := i.toRingHom.comp (const U)
  have hr : Module.finrank B U = l := by
    apply Nat.pow_right_injective (Fintype.one_lt_card : 1 < Fintype.card B)
    change Fintype.card B ^ Module.finrank B U = Fintype.card B ^ l
    rw [← Module.card_eq_pow_finrank,hb,← pow_mul,hu]
  choose a ha using restrict_constants j hb
  let ψ : G →* Gal(U/B) :=
    { toFun := a
      map_one' := by
        ext x
        exact j.injective (ha 1 x).symm
      map_mul' g h := by
        ext x
        apply j.injective
        rw [← ha,AlgEquiv.mul_apply,AlgEquiv.mul_apply,← ha,← ha] }
  have hψ (g : G) (x : U) : g (j x) = j (ψ g x) := ha g x
  let φ := frobeniusAlgEquivOfAlgebraic B U
  choose u hu' using fun g : G => (bijective_frobeniusAlgEquivOfAlgebraic_pow B U).2 (ψ g)
  let n (g : G) := (u g).val
  have hn (g : G) : φ ^ n g = ψ g := hu' g
  have hφ : orderOf φ = l := (orderOf_frobeniusAlgEquivOfAlgebraic B U).trans hr
  have hlt (g : G) : n g < l := hr ▸ (u g).isLt
  have hi (g : G) (d : ℕ) (hd : d < l) (he : ψ g = φ^d) : n g = d := by
    have hh := pow_eq_pow_iff_modEq.mp ((hn g).trans he)
    rw [hφ] at hh
    exact Nat.ModEq.eq_of_lt_of_lt hh (hlt g) hd
  have act (g : G) (z : E) (hz : z^(2^(f*l)) = z) : g z = z^(2^(f*n g)) := by
    rw [← hu] at hz
    obtain ⟨x,rfl⟩ := Ramification.Compare.Transport.field_range j hz
    rw [hψ,← hn,AlgEquiv.coe_pow,coe_frobeniusAlgEquivOfAlgebraic_iterate,map_pow,hb,pow_mul]
  refine ⟨n,hi 1 0 (by omega) (by rw [map_one,pow_zero]),?_,?_,act,?_,?_⟩
  · intro g h
    rw [← hφ,← pow_eq_pow_iff_modEq,pow_add,hn,hn,hn,map_mul]
  · intro σ g
    apply hi _ _ (hlt g)
    rw [map_mul,map_mul,map_inv,← hn g,← hn σ,← pow_add,add_comm,pow_add,
      mul_assoc,mul_inv_cancel,mul_one]
  · intro g hg
    apply hi _ _ (by omega : 0 < l)
    rw [pow_zero]
    apply AlgEquiv.ext
    intro x
    exact j.injective ((hψ g x).symm.trans (hg x))
  let : Algebra (Laurent U) E := i.toRingHom.toAlgebra
  let : IsScalarTower (Laurent B) (Laurent U) E :=
    IsScalarTower.of_algebraMap_eq (fun a => (i.commutes a).symm)
  let γ := (Place.lift B U φ).liftNormal E
  refine ⟨γ,hi γ 1 hl ?_⟩
  rw [pow_one]
  apply AlgEquiv.ext
  intro x
  apply j.injective
  rw [← hψ]
  change γ (algebraMap (Laurent U) E (const U x)) =
    algebraMap (Laurent U) E (const U (φ x))
  rw [show γ = (Place.lift B U φ).liftNormal E from rfl,AlgEquiv.liftNormal_commutes]
  exact congrArg _ (change_const φ.toRingEquiv.toRingHom x)

omit [Fintype U] in
/-- All translations occur already above the unramified extension. -/
theorem translations [IsGalois (Laurent B) E] [CharP E 2] (i : Laurent U →ₐ[Laurent B] E)
    {n : G → ℕ} (hn : FrobeniusData B U E (i.toRingHom.comp (const U)) f l n)
    (hb : Fintype.card B = 2^f) (hf : 0 < f) {Y : E}
    (hY : algebraMap (Laurent B) E (s B) * (Y^(2^f)+Y) = 1) (b : B) :
    ∃ g : G, n g = 0 ∧ g Y - Y = algebraMap (Laurent B) E (const B b) := by
  let : Algebra (Laurent U) E := i.toRingHom.toAlgebra
  let : IsScalarTower (Laurent B) (Laurent U) E :=
    IsScalarTower.of_algebraMap_eq (fun a => (i.commutes a).symm)
  let : IsGalois (Laurent U) E := IsGalois.tower_top_of_isGalois (Laurent B) (Laurent U) E
  have he : algebraMap (Laurent U) E (algebraMap (PowerSeries U) (Laurent U) PowerSeries.X)
      * (Y-Y^(2^f)) = 1 := by
    change algebraMap (Laurent U) E (s U) * _ = _
    have hh : Y-Y^(2^f) = Y^(2^f)+Y := by linear_combination -twice (Y^(2^f))
    rw [← Place.parameter B U,← IsScalarTower.algebraMap_apply (Laurent B) (Laurent U) E,hh,hY]
  have hz : (algebraMap (Laurent B) E (const B b))^(2^f) = algebraMap (Laurent B) E (const B b) := by
    rw [← map_pow,← map_pow,← hb,pow_card]
  obtain ⟨g,hg⟩ := Slope.Pole.translations (Place.isPrime U) (inside U) (simple U) hf he hz
  let a := g.restrictScalars (Laurent B)
  exact ⟨a,hn.fixed a (fun x => g.commutes _),sub_eq_iff_eq_add'.mpr hg⟩

end
end UnitDistance.Ihara.Wild
