module

public import Ihara.PrincipalParts
public import Ihara.Characters
public import Ihara.Restriction

@[expose] public section

/-!
# Restriction through local Artin–Schreier classes

The local data consist of a space of right sides, principal parts and
their difference maps. Everywhere the regular classes cost at most one
dimension per place. We assemble the local conditions before applying
the principal-parts count.
-/

namespace Ihara
open Module LinearMap
noncomputable section
set_option autoImplicit false

variable {k O W B V : Type} [Field k] [AddCommGroup O] [Module k O]
    [AddCommGroup W] [Module k W] [AddCommGroup B] [Module k B]
    [AddCommGroup V] [Module k V]

/-- Data at one place. At a marked place whose local inertia is already
killed the principal-parts space may be zero. -/
structure LocalClasses (k O B : Type) [Field k] [AddCommGroup O] [Module k O]
    [AddCommGroup B] [Module k B] (L : O →ₗ[k] O) where
  V : Type
  [addV : AddCommGroup V]
  [modV : Module k V]
  W : Type
  [addW : AddCommGroup W]
  [modW : Module k W]
  loc : O →ₗ[k] V
  classMap : V →ₗ[k] B
  allClasses : Function.Surjective classMap
  part : V →ₗ[k] W
  allParts : Function.Surjective part
  localDiff : V →ₗ[k] V
  commutes : ∀ a, loc (L a) = localDiff (loc a)
  trivial : ∀ v, classMap (localDiff v) = 0
  D : W →ₗ[k] W
  descends : ∀ v, part (localDiff v) = D (part v)
  inj : Function.Injective D
  line : k →ₗ[k] B
  regular : ∀ v, part v = 0 → classMap v ∈ line.range

attribute [instance] LocalClasses.addV LocalClasses.modV LocalClasses.addW LocalClasses.modW

namespace LocalClasses

variable {L : O →ₗ[k] O} (C : LocalClasses k O B L)

def pole : O →ₗ[k] C.W := C.part.comp C.loc

theorem pole_diff (a : O) : C.pole (L a) = C.D (C.pole a) := by
  rw [pole,comp_apply,C.commutes,C.descends,comp_apply]

def rep : B →ₗ[k] C.V :=
  (C.classMap.exists_rightInverse_of_surjective (range_eq_top.mpr C.allClasses)).choose

theorem rep_class (b : B) : C.classMap (C.rep b) = b :=
  LinearMap.congr_fun
    (C.classMap.exists_rightInverse_of_surjective (range_eq_top.mpr C.allClasses)).choose_spec b

def polarRep : B →ₗ[k] C.W := C.part.comp C.rep

theorem match_poles (a : O) (b : B) (w : C.W) (he : C.pole a = C.polarRep b + C.D w) :
    C.classMap (C.loc a) - b ∈ C.line.range := by
  obtain ⟨v,rfl⟩ := C.allParts w
  have h : C.part (C.loc a - C.rep b - C.localDiff v) = 0 := by
    rw [map_sub,map_sub,C.descends]
    change C.pole a - C.polarRep b - C.D (C.part v) = 0
    rw [he,add_sub_cancel_left,sub_self]
  have hr := C.regular _ h
  rwa [map_sub,map_sub,C.trivial,C.rep_class,sub_zero] at hr

end LocalClasses

variable {p : ℕ} [Fact p.Prime] {Γ I R : Type} [Group Γ] [TopologicalSpace Γ]
    [CommRing R] [Fintype I] {H : I → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [Module (ZMod p) O] {E : Resolution (ZMod p) Γ R}

namespace FixedModel

variable (F : FixedModel E O) (C : ∀ i, LocalClasses (ZMod p) O (chars (ZMod p) (H i)) F.L)

def principal : O →ₗ[ZMod p] (∀ i, (C i).W) := LinearMap.pi (fun i => (C i).pole)

/-- A single principal-parts cokernel for the whole set of places. -/
theorem restriction_loss (r : ∀ i, H i →* Γ) (hr : ∀ i, Continuous (r i))
    (ha : ∀ a i, (resScalar (ZMod p) r hr (F.character a)) i = (C i).classMap ((C i).loc a))
    (u : ZMod p →ₗ[ZMod p] O) (ev : O →ₗ[ZMod p] ZMod p)
    (hu : ∀ a, ev (u a) = a) (he : ∀ a, ev (F.L a) = 0)
    (hc : ∀ a, F.principal C (u a) = 0)
    [FiniteDimensional (ZMod p) ((∀ i, (C i).W) ⧸ (F.principal C).range)]
    {c : ℕ} (hcost : Fintype.card I ≤ c+1) :
    Loss c (resScalar (ZMod p) r hr) := by
  let g := F.principal C
  let D := LinearMap.piMap (fun i => (C i).D)
  let σ := LinearMap.piMap (fun i => (C i).polarRep)
  let j := LinearMap.piMap (fun i => (C i).line)
  have hd : finrank (ZMod p) j.range ≤ c+1 := by
    apply (LinearMap.finrank_range_le j).trans
    rw [finrank_pi]
    exact hcost
  refine Loss.of_principal_parts _ g g.range.mkQ g.range.mkQ_surjective
    g.range.ker_mkQ.symm F.L D ?_ (fun a => funext fun i => (C i).pole_diff a)
    F.character F.ker_character.le u hc (F.constants_injective u ev hu he)
    σ j.range hd ?_
  · intro v w h
    exact funext fun i => (C i).inj (congrFun h i)
  · intro a b w hw
    have h (i : I) : ∃ t, (C i).line t =
        resScalar (ZMod p) r hr (F.character a) i - b i := by
      rw [ha]
      exact (C i).match_poles a (b i) (w i) (congrFun hw i)
    choose t ht using h
    exact ⟨t,funext ht⟩

end FixedModel
end
end Ihara
