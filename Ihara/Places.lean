module

public import Ihara.Constants
public import Ihara.Fields
public import Ihara.Expanded

@[expose] public section

/-!
# A field criterion with explicit completions

All local groups before taking the prescribed quotients are absolute
Galois groups. The quotient at a split place is trivial. One rational
completion detects constants, even when the affine ring has no rational
specialization.
-/

namespace Ihara
noncomputable section
set_option autoImplicit false
open Module asClosure

structure PlaceData (p : ℕ) [Fact p.Prime] (K Ω P : Type) [Field K] [Field Ω]
    [Algebra K Ω] [Group P] where
  F : Type
  Ψ : Type
  [field : Field F]
  [ambient : Field Ψ]
  [algebra : Algebra F Ψ]
  [charF : CharP F p]
  [charΨ : CharP Ψ p]
  [modF : Module (ZMod p) F]
  [sep : IsSepClosed Ψ]
  [galois : IsGalois F Ψ]
  square : Square K Ω F Ψ
  regular : Regular p F
  e : Gal(Ψ/F) →* P
  onto : Function.Surjective e
  lc : IsLocallyConstant e

attribute [instance] PlaceData.field PlaceData.ambient PlaceData.algebra PlaceData.charF
  PlaceData.charΨ PlaceData.modF PlaceData.sep PlaceData.galois

namespace PlaceData

variable {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [CharP Ω p] [IsSepClosed Ω] [IsGalois K Ω]
    (O : Type) [CommRing O] [Algebra O K] [Algebra O Ω] [IsScalarTower O K Ω]
    {I : Type} {P : I → Type} [∀ i, Group (P i)]
    (D : ∀ i, PlaceData p K Ω (P i))

def places : Places (GroupOfCover p O K Ω) P where
  H i := Gal((D i).Ψ/(D i).F)
  r i := (D i).square.toAffine p O
  continuous i := (D i).square.continuous_toAffine p O
  e i := (D i).e
  onto i := (D i).onto
  lc i := (D i).lc

section
variable [CharP O p] [Module (ZMod p) O]

abbrev principal : O →ₗ[ZMod p] (∀ i, (D i).F ⧸ (D i).regular.U) :=
  LinearMap.pi fun i => (D i).regular.U.mkQ.comp ((D i).square.onBase p O)

abbrev Cokernel := (∀ i, (D i).F ⧸ (D i).regular.U) ⧸ (principal O D).range

theorem constants_zero (c : ZMod p) : principal O D (constants p O c) = 0 := by
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective c
  rw [constants_nat]
  funext i
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change (D i).square.loc (algebraMap O K n) ∈ (D i).regular.U
  rw [map_natCast,map_natCast]
  exact Regular.constants_mem p _ (D i).regular n

variable [IsDomain O] [IsIntegrallyClosed O] [IsFractionRing O K]

def classes (i : I) : LocalClasses (ZMod p) O
    (chars (ZMod p) ((places O D).H i)) (model p O K Ω).L :=
  Absolute.localClasses p (D i).F (D i).Ψ (D i).regular.U (D i).regular.wp_iff _
    ((D i).square.onBase p O) ((D i).square.onBase_wp p O)
    (D i).regular.line (D i).regular.lift

theorem character_eq (a : O) (i : I) :
    resScalar (ZMod p) (places O D).r (places O D).continuous ((model p O K Ω).character a) i =
      (classes O D i).classMap ((classes O D i).loc a) :=
  Subtype.ext <| funext fun x => (D i).square.compatible p O a x

def DetectsOne : Prop := ∃ i, ∀ z, Absolute.wp p (D i).F z ≠ 1

theorem no_global_primitive (h : DetectsOne D) (z : O) : (model p O K Ω).L z ≠ 1 := by
  obtain ⟨i,hi⟩ := h
  intro hz
  apply hi ((D i).square.onBase p O z)
  rw [← (D i).square.onBase_wp p O,hz]
  exact map_one ((D i).square.loc.comp (algebraMap O K))

variable [Fintype I] [FiniteDimensional (ZMod p) (Cokernel O D)]

theorem loss (h : DetectsOne D) {c : ℕ} (hc : Fintype.card I ≤ c+1) :
    Loss c (resScalar (ZMod p) (places O D).r (places O D).continuous) := by
  obtain ⟨ev,hu,he⟩ := constant_detector p O (model p O K Ω).L (no_global_primitive O D h)
  let _ : FiniteDimensional (ZMod p)
      ((∀ i, (classes O D i).W) ⧸ ((model p O K Ω).principal (classes O D)).range) :=
    inferInstanceAs (FiniteDimensional (ZMod p) (Cokernel O D))
  exact (model p O K Ω).restriction_loss (classes O D) (places O D).r
    (places O D).continuous (character_eq O D) (constants p O) ev hu he (constants_zero O D) hc

variable [∀ i, Fintype (P i)]

theorem covers (h : DetectsOne D) {c : ℕ} (hc : Fintype.card I ≤ c+1)
    (hd : Deficit (ZMod p) P c) : Unbounded (places O D) p :=
  unbounded_of_deficit (loss O D h hc) (vanishing p O K Ω) hd

theorem fields (h : DetectsOne D) {c : ℕ} (hc : Fintype.card I ≤ c+1)
    (hd : Deficit (ZMod p) P c) (m : ℕ) :
    ∃ L : IntermediateField K Ω, Admissible (places O D) L ∧ m < finrank K L :=
  fields_of_unbounded (covers O D h hc hd) m

end

/-- At a split place every element of the global cover maps into F. -/
theorem specializes {L : IntermediateField K Ω} (hL : Admissible (places O D) L)
    (i : I) [Subsingleton (P i)] (z : Ω) (hz : z ∈ L) :
    ∃ a : (D i).F, algebraMap (D i).F (D i).Ψ a = (D i).square.j z := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  rw [← (D i).square.commute σ z]
  exact congrArg (D i).square.j
    (hL.localKernel i σ (Subsingleton.elim _ _) ((D i).square.restrict σ) rfl z hz)

end PlaceData
end
end Ihara
