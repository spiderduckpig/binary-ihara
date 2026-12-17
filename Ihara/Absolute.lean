module

public import Ihara.Affine
public import Ihara.LocalClasses

@[expose] public section

/-!
# Characters of the full absolute Galois group

For a field every nonzero difference is already a unit. Thus the finite
coordinate argument gives trace-one stages in the full separable closure.
We use this at the local places, where arbitrary ramified characters are
permitted before imposing the local quotient.
-/

namespace Ihara.Absolute

noncomputable section
set_option autoImplicit false

variable (p : ℕ) (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [Fact p.Prime] [CharP Ω p] [IsSepClosed Ω] [IsGalois K Ω]

def wp (R : Type) [CommRing R] [CharP R p] : R →+ R :=
  (frobenius R p).toAddMonoidHom - AddMonoidHom.id _

theorem wp_eq (R : Type) [CommRing R] [CharP R p] (x : R) :
    wp p R x = x^p - x := rfl

theorem wp_onto : Function.Surjective (wp p Ω) := by
  intro a
  obtain ⟨z,hz⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C'
    p p (1 : Ω) (-1) (-a) dvd_rfl (Fact.out : p.Prime).two_le (neg_ne_zero.mpr one_ne_zero)
  rw [one_mul,neg_one_mul,← sub_eq_add_neg,← sub_eq_add_neg,sub_eq_zero] at hz
  exact ⟨z,hz⟩

def resolution : Resolution (ZMod p) Gal(Ω/K) Ω where
  scalar := ZMod.castHom (m := p) dvd_rfl Ω
  faithful := RingHom.injective _
  act x := x.toAlgHom.toRingHom
  identity _ := rfl
  mul _ _ _ := rfl
  fixed := by
    intro x a
    obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective a
    rw [map_natCast,map_natCast]
  smooth := asClosure.galois_smooth K Ω
  D := wp p Ω
  comm := by
    intro x a
    rw [wp_eq,wp_eq,map_sub,map_pow]
  onto := wp_onto p Ω
  exactness := by
    intro z
    rw [wp_eq,sub_eq_zero]
    constructor
    · intro h
      obtain ⟨m,hm⟩ := (mem_bot_iff_intCast p Ω).mp
        ((Subfield.mem_bot_iff_pow_eq_self Ω p).mpr h)
      exact ⟨m,(map_intCast _ m).trans hm⟩
    · rintro ⟨c,rfl⟩
      rw [← map_pow,ZMod.pow_card]

theorem traces : (resolution p K Ω).FiniteTraces := by
  apply (resolution p K Ω).finiteTraces_of_detection (algebraMap K Ω)
  · exact fun x => x.commutes
  · exact fun z => (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr
  · exact (algebraMap K Ω).injective
  · exact fun a => Algebra.IsIntegral.isIntegral a
  · intro u
    refine ⟨↑u,u.finite_toSet,?_,fun _ h => h⟩
    intro x h a ha
    exact sub_eq_zero.mp (not_not.mp (fun hn => h a ha (isUnit_iff_ne_zero.mpr hn)))
  · intro x y h
    exact AlgEquiv.ext h

variable [CharP K p] [Module (ZMod p) K]

def model : FixedModel (resolution p K Ω) K where
  embed := (algebraMap K Ω).toAddMonoidHom
  inj := (algebraMap K Ω).injective
  fixed := fun x => x.commutes
  exhaustive := fun z => (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr
  L := (wp p K).toZModLinearMap p
  difference := by
    intro a
    change algebraMap K Ω (a^p-a) = (algebraMap K Ω a)^p - algebraMap K Ω a
    rw [map_sub,map_pow]

theorem character_surjective : Function.Surjective (model p K Ω).character :=
  (model p K Ω).surj_character (traces p K Ω)

variable (U : Submodule (ZMod p) K)
    (hU : ∀ x, wp p K x ∈ U ↔ x ∈ U)

def onParts (U : Submodule (ZMod p) K) (hU : ∀ x, wp p K x ∈ U ↔ x ∈ U) :
    (K ⧸ U) →ₗ[ZMod p] (K ⧸ U) :=
  U.mapQ U ((wp p K).toZModLinearMap p) (fun x hx => (hU x).mpr hx)

theorem parts_inj : Function.Injective (onParts p K U hU) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro z hz
  obtain ⟨x,rfl⟩ := U.mkQ_surjective z
  have he : U.mkQ (wp p K x) = 0 := LinearMap.mem_ker.mp hz
  have hm : wp p K x ∈ U := by
    exact Submodule.Quotient.mk_eq_zero U |>.mp he
  exact (Submodule.mem_bot (ZMod p)).mpr ((Submodule.Quotient.mk_eq_zero U).mpr ((hU x).mp hm))

variable {O : Type} [AddCommGroup O] [Module (ZMod p) O]

def localClasses (L : O →ₗ[ZMod p] O) (loc : O →ₗ[ZMod p] K)
    (hl : ∀ a, loc (L a) = wp p K (loc a))
    (unitLine : ZMod p →ₗ[ZMod p] K)
    (hline : ∀ x ∈ U, ∃ c y, x = unitLine c + wp p K y) :
    LocalClasses (ZMod p) O (chars (ZMod p) Gal(Ω/K)) L where
  V := K
  W := K ⧸ U
  loc := loc
  classMap := (model p K Ω).character
  allClasses := character_surjective p K Ω
  part := U.mkQ
  allParts := U.mkQ_surjective
  localDiff := (model p K Ω).L
  commutes := hl
  trivial := by
    intro x
    apply LinearMap.mem_ker.mp
    rw [FixedModel.ker_character]
    exact ⟨x,rfl⟩
  D := onParts p K U hU
  descends _ := rfl
  inj := parts_inj p K U hU
  line := (model p K Ω).character.comp unitLine
  regular := by
    intro x hx
    obtain ⟨c,y,hy⟩ := hline x ((Submodule.Quotient.mk_eq_zero U).mp hx)
    have hz : (model p K Ω).character (wp p K y) = 0 := by
      apply LinearMap.mem_ker.mp
      rw [FixedModel.ker_character]
      exact ⟨y,rfl⟩
    exact ⟨c,by rw [hy,map_add,hz,add_zero]; rfl⟩

end
end Ihara.Absolute
