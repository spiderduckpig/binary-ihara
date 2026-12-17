module

public import Ihara.Trace
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

/-!
# Artin–Schreier characters on fixed elements

For a coefficient ring with an equivariant exact sequence, a fixed right
side defines a scalar character. Its class vanishes precisely on the image
of the difference operator on fixed elements. Trace-one stages suffice
for every scalar character to arise this way.
-/

namespace Ihara

noncomputable section
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime]
    {Γ R O : Type} [Group Γ] [TopologicalSpace Γ] [CommRing R]
    [AddCommGroup O] [Module (ZMod p) O]

structure FixedModel (E : Resolution (ZMod p) Γ R) (O : Type)
    [AddCommGroup O] [Module (ZMod p) O] where
  embed : O →+ R
  inj : Function.Injective embed
  fixed : ∀ x a, E.act x (embed a) = embed a
  exhaustive : ∀ z, (∀ x, E.act x z = z) → ∃ a, embed a = z
  L : O →ₗ[ZMod p] O
  difference : ∀ a, embed (L a) = E.D (embed a)

namespace FixedModel

variable {E : Resolution (ZMod p) Γ R} (F : FixedModel E O)

def Represents (a : O) (b : chars (ZMod p) Γ) : Prop :=
  ∃ z : R, E.D z = F.embed a ∧ ∀ x, E.act x z - z = E.scalar (b.val x)

theorem represents_exists (a : O) : ∃ b, F.Represents a b := by
  obtain ⟨z,hz⟩ := E.onto (F.embed a)
  have hz' (x : Γ) : E.D (E.act x z - z) = 0 := by
    rw [map_sub,E.comm,hz,F.fixed,sub_self]
  choose b hb using fun x => (E.exactness _).mp (hz' x)
  refine ⟨⟨b,?_,?_⟩,z,hz,fun x => (hb x).symm⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    exact ((E.smooth z).eventually_eq x).mono fun y hy =>
      E.faithful ((hb y).trans ((congrArg (· - z) hy).trans (hb x).symm))
  · intro x y
    apply E.faithful
    rw [map_add,hb,hb,hb,E.mul]
    have h := congrArg (E.act x) (hb y)
    rw [E.fixed,map_sub,hb] at h
    rw [h]
    abel

theorem unique {a : O} {b c : chars (ZMod p) Γ}
    (hb : F.Represents a b) (hc : F.Represents a c) : b = c := by
  obtain ⟨z,hz,he⟩ := hb
  obtain ⟨w,hw,hf⟩ := hc
  obtain ⟨u,hu⟩ := (E.exactness (z-w)).mp (by rw [map_sub,hz,hw,sub_self])
  apply Subtype.ext
  funext x
  apply E.faithful
  have h := E.fixed x u
  rw [hu,map_sub] at h
  rw [← he,← hf]
  exact sub_eq_sub_iff_sub_eq_sub.mp h

def asHom : O →+ chars (ZMod p) Γ where
  toFun a := (F.represents_exists a).choose
  map_zero' := by
    apply F.unique (F.represents_exists 0).choose_spec
    refine ⟨0,by rw [map_zero,map_zero],?_⟩
    intro x
    change E.act x 0 - 0 = E.scalar 0
    rw [map_zero,map_zero,sub_zero]
  map_add' a b := by
    apply F.unique (F.represents_exists (a+b)).choose_spec
    obtain ⟨u,hu,he⟩ := (F.represents_exists a).choose_spec
    obtain ⟨v,hv,hf⟩ := (F.represents_exists b).choose_spec
    refine ⟨u+v,by rw [map_add,hu,hv,map_add],?_⟩
    intro x
    change E.act x (u+v) - (u+v) =
      E.scalar ((F.represents_exists a).choose.val x + (F.represents_exists b).choose.val x)
    rw [map_add,map_add,← he,← hf]
    abel

def character : O →ₗ[ZMod p] chars (ZMod p) Γ := F.asHom.toZModLinearMap p

theorem represents (a : O) : F.Represents a (F.character a) :=
  (F.represents_exists a).choose_spec

theorem ker_character : F.character.ker = F.L.range := by
  apply le_antisymm
  · intro a ha
    obtain ⟨z,hz,he⟩ := F.represents a
    have h (x : Γ) : E.act x z = z := by
      have h0 : (F.character a).val x = 0 :=
        congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp ha)) x
      exact sub_eq_zero.mp ((he x).trans (by rw [h0,map_zero]))
    obtain ⟨b,hb⟩ := F.exhaustive z h
    exact ⟨b,F.inj (by rw [F.difference,hb,hz])⟩
  · rintro _ ⟨a,rfl⟩
    apply LinearMap.mem_ker.mpr
    refine F.unique (F.represents _) ⟨F.embed a,(F.difference a).symm,?_⟩
    intro x
    change E.act x (F.embed a) - F.embed a = E.scalar 0
    rw [F.fixed,sub_self,map_zero]

theorem surj_character (ht : E.FiniteTraces) : Function.Surjective F.character := by
  intro b
  obtain ⟨z,hz⟩ := E.additive_primitive ht b
  have h (x : Γ) : E.act x (E.D z) = E.D z := by
    apply sub_eq_zero.mp
    rw [← E.comm,← map_sub,hz]
    exact (E.exactness _).mpr ⟨b.val x,rfl⟩
  obtain ⟨a,ha⟩ := F.exhaustive _ h
  exact ⟨a,F.unique (F.represents a) ⟨z,ha.symm,hz⟩⟩

/-- A rational specialization kills the Artin–Schreier image and
detects constants, so no nonzero constant defines the zero character. -/
theorem constants_injective (u : ZMod p →ₗ[ZMod p] O) (ev : O →ₗ[ZMod p] ZMod p)
    (hu : ∀ a, ev (u a) = a) (he : ∀ a, ev (F.L a) = 0) :
    Function.Injective (F.character.comp u) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro a ha
  have h : u a ∈ F.character.ker := LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp ha)
  rw [F.ker_character] at h
  obtain ⟨x,hx⟩ := h
  exact (Submodule.mem_bot (ZMod p)).mpr (by rw [← hu a,← hx,he])

variable {H T U : Type} [Group H] [TopologicalSpace H] [CommRing T]
    [AddCommGroup U] [Module (ZMod p) U] {E' : Resolution (ZMod p) H T}

theorem restrict_character (F' : FixedModel E' U)
    (r : H →* Γ) (e : O →ₗ[ZMod p] U) (j : R →+ T)
    (hj : ∀ a, j (F.embed a) = F'.embed (e a))
    (hD : ∀ z, j (E.D z) = E'.D (j z))
    (ha : ∀ x z, j (E.act (r x) z) = E'.act x (j z))
    (hc : ∀ a, j (E.scalar a) = E'.scalar a)
    (a : O) (x : H) : (F.character a).val (r x) = (F'.character (e a)).val x := by
  obtain ⟨z,hz,he⟩ := F.represents a
  obtain ⟨w,hw,hf⟩ := F'.represents (e a)
  obtain ⟨u,hu⟩ := (E'.exactness (j z - w)).mp (by rw [map_sub,← hD,hz,hj,hw,sub_self])
  have h := E'.fixed x u
  rw [hu,map_sub] at h
  apply E'.faithful
  rw [← hc,← he,map_sub,ha,← hf]
  exact sub_eq_sub_iff_sub_eq_sub.mp h

end FixedModel
end
end Ihara
