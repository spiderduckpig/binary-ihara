module

public import Ihara.ASClosure
public import Ihara.Characters
public import Ihara.Effective
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite

@[expose] public section

/-!
# Scalar lifting over an integrally closed affine ring

Take the image of the absolute Galois group on the affine Artin–Schreier
ring. It is compact, and only the base ring is fixed. The scalar lifting
lemma and the character description now have no cohomological hypotheses.
-/

namespace Ihara.asClosure

noncomputable section
set_option autoImplicit false

variable (p : ℕ) (O K Ω : Type) [CommRing O] [Field K] [Field Ω]
    [Algebra O K] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω]

theorem galois_fixed (g : Gal(Ω/K)) (a : O) :
    g (algebraMap O Ω a) = algebraMap O Ω a := by
  rw [IsScalarTower.algebraMap_apply O K Ω,g.commutes]

theorem galois_preserves (g : Gal(Ω/K)) {z : Ω} (hz : z ∈ asClosure p O Ω) :
    g z ∈ asClosure p O Ω :=
  map_mem p O Ω (O' := O) g.toAlgHom.toRingHom
    (fun a => by
      change g (algebraMap O Ω a) ∈ asClosure p O Ω
      rw [galois_fixed O K Ω]
      exact Subalgebra.algebraMap_mem _ a) hz

def galoisAction (g : Gal(Ω/K)) : asClosure p O Ω →+* asClosure p O Ω where
  toFun z := ⟨g z.val,galois_preserves p O K Ω g z.property⟩
  map_one' := Subtype.ext (map_one g)
  map_zero' := Subtype.ext (map_zero g)
  map_add' _ _ := Subtype.ext (map_add g _ _)
  map_mul' _ _ := Subtype.ext (map_mul g _ _)

theorem galois_smooth [Algebra.IsIntegral K Ω] (a : Ω) :
    IsLocallyConstant (fun g : Gal(Ω/K) => g a) := by
  apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
  intro g
  let r := fun x : Gal(Ω/K) => g⁻¹ * x
  have hr : Continuous r := continuous_const.mul continuous_id
  have he : (fun x : Gal(Ω/K) => x a) ⁻¹' {g a} =
      r ⁻¹' (MulAction.stabilizer Gal(Ω/K) a : Set Gal(Ω/K)) := by
    ext x
    change x a = g a ↔ g.symm (x a) = a
    exact g.symm_apply_eq.symm
  rw [he]
  exact hr.isOpen_preimage _ (stabilizer_isOpen_of_isIntegral a)

variable [Fact p.Prime] [CharP Ω p] [IsSepClosed Ω] [IsGalois K Ω]

def absolute : Resolution (ZMod p) Gal(Ω/K) (asClosure p O Ω) where
  scalar := scalar p O Ω
  faithful := (scalar p O Ω).injective
  act := galoisAction p O K Ω
  identity _ := rfl
  mul _ _ _ := rfl
  fixed := by
    intro x a
    obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective a
    rw [map_natCast,map_natCast]
  smooth := by
    intro a
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    exact ((galois_smooth K Ω a.val).eventually_eq x).mono fun _ h => Subtype.ext h
  D := D p O Ω
  comm := by
    intro x a
    rw [D_eq,D_eq,map_sub,map_pow]
  onto := surjective p O Ω
  exactness := exactness p O Ω

abbrev GroupOfCover := (absolute p O K Ω).Deck

def affine : Resolution (ZMod p) (GroupOfCover p O K Ω) (asClosure p O Ω) :=
  (absolute p O K Ω).effective

theorem base_fixed (x : Gal(Ω/K)) (a : O) :
    (absolute p O K Ω).act x (algebraMap O (asClosure p O Ω) a) =
      algebraMap O (asClosure p O Ω) a :=
  Subtype.ext (galois_fixed O K Ω x a)

theorem generated : (absolute p O K Ω).Generated := by
  intro S hs hd a
  let T : Subalgebra O Ω :=
    { carrier := {z | ∃ h : z ∈ asClosure p O Ω, (⟨z,h⟩ : asClosure p O Ω) ∈ S}
      one_mem' := ⟨Subalgebra.one_mem _,S.one_mem⟩
      zero_mem' := ⟨Subalgebra.zero_mem _,S.zero_mem⟩
      add_mem' := by
        rintro x y ⟨hx,h⟩ ⟨hy,h'⟩
        exact ⟨Subalgebra.add_mem _ hx hy,S.add_mem h h'⟩
      mul_mem' := by
        rintro x y ⟨hx,h⟩ ⟨hy,h'⟩
        exact ⟨Subalgebra.mul_mem _ hx hy,S.mul_mem h h'⟩
      algebraMap_mem' := fun u =>
        ⟨Subalgebra.algebraMap_mem _ u,hs _ (fun x => base_fixed p O K Ω x u)⟩ }
  have h : asClosure p O Ω ≤ T := by
    apply least
    rintro z ⟨hz,hz'⟩
    have hm := closed p O Ω hz
    exact ⟨hm,hd ⟨z,hm⟩ hz'⟩
  obtain ⟨_,ha⟩ := h a.property
  exact ha

variable [IsDomain O] [IsIntegrallyClosed O] [IsFractionRing O K]

theorem fixed_base (a : asClosure p O Ω) (ha : ∀ g, (absolute p O K Ω).act g a = a) :
    ∃ b : O, algebraMap O (asClosure p O Ω) b = a := by
  have he (g : Gal(Ω/K)) : g a.val = a.val := congrArg Subtype.val (ha g)
  obtain ⟨x,hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed a.val).mpr he
  have hi : IsIntegral O (algebraMap K Ω x) := hx.symm ▸ integral_member p O Ω a.property
  have hi' : IsIntegral O x := isIntegral_algebraMap_iff.mp hi
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi'
  refine ⟨b,Subtype.ext ?_⟩
  change algebraMap O Ω b = a.val
  rw [IsScalarTower.algebraMap_apply O K Ω,hb,hx]

include K in
theorem base_inj : Function.Injective (algebraMap O (asClosure p O Ω)) := by
  intro a b h
  have he : algebraMap O Ω a = algebraMap O Ω b := congrArg Subtype.val h
  rw [IsScalarTower.algebraMap_apply O K Ω,IsScalarTower.algebraMap_apply O K Ω] at he
  exact IsFractionRing.injective O K ((algebraMap K Ω).injective he)

theorem traces : (affine p O K Ω).FiniteTraces :=
  (absolute p O K Ω).effective_traces (generated p O K Ω)
    (algebraMap O (asClosure p O Ω)) (base_fixed p O K Ω) (fixed_base p O K Ω)
    (base_inj p O K Ω) (integral_map p O Ω)

theorem vanishing : ScalarH2 (ZMod p) (GroupOfCover p O K Ω) :=
  (affine p O K Ω).scalarH2 (traces p O K Ω)

variable [CharP O p] [Module (ZMod p) O]

def model : FixedModel (affine p O K Ω) O where
  embed := (algebraMap O (asClosure p O Ω)).toAddMonoidHom
  inj := base_inj p O K Ω
  fixed := fun x a => ((absolute p O K Ω).effective_fixed _).mpr
    (fun g => base_fixed p O K Ω g a) x
  exhaustive := fun z h => fixed_base p O K Ω z
    (((absolute p O K Ω).effective_fixed z).mp h)
  L := ((frobenius O p).toAddMonoidHom - AddMonoidHom.id O).toZModLinearMap p
  difference := by
    intro a
    change algebraMap O (asClosure p O Ω) (a^p-a) =
      (algebraMap O (asClosure p O Ω) a)^p - algebraMap O (asClosure p O Ω) a
    rw [map_sub,map_pow]

theorem character_surjective :
    Function.Surjective (model p O K Ω).character :=
  (model p O K Ω).surj_character (traces p O K Ω)

end
end Ihara.asClosure
