module

public import UnitDistance.Ihara.Higher.Coboundaries
public import UnitDistance.Ihara.Fox.Basic

@[expose] public section

/-!
# Local requests in the represented global coefficient module

The Fox condition lets us inflate a derivation along the local quotient.
The resulting crossed functions remember each value of that derivation,
since both group images span their algebras.
-/
namespace UnitDistance.Ihara.Higher
open GroupAugmentation Module
open _root_.Ihara
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Model
variable {k P : Type} [Field k] [Group P] (M : Model k P)

instance finite [Finite P] : FiniteDimensional k M.R :=
  Module.Finite.of_surjective M.π.toLinearMap M.onto

theorem ε_group (p : P) : M.ε (group M.π p) = 1 := by
  rw [← basis_eq, M.aug, augmentation_delta]

end Model

namespace Envelope
variable {k Γ I : Type} [Field k] [Group Γ] [TopologicalSpace Γ]
    {P : I → Type} [∀ i, Group (P i)] {T : Places Γ P}
    (C : Cover T 2) (M : ∀ i, Model k (P i))

abbrev Request (i : I) (n : ℕ) :=
  Fox.Der (M i).ε (φ C.f M i) (F (q C.f M)) n

variable {i : I} {n : ℕ}

def values (d : Request C M i n) (p : P i) (g : C.G) : k :=
  d.val (group (M i).π p) (group (q C.f M) g)

theorem values_mem (d : Request C M i n) (p : P i) :
    values C M d p ∈ U (q C.f M) n := by
  apply (mem_U _).mpr
  exact ⟨d.val (group (M i).π p),d.property.2 _,fun g => rfl⟩

theorem values_mul (d : Request C M i n) (p p' : P i) (g : C.G) :
    values C M d (p*p') g = values C M d p g + values C M d p' (g * C.f i p) := by
  unfold values
  rw [map_mul, Fox.Der.mul, φ_group, Model.ε_group, one_mul, map_mul (group (q C.f M)), add_comm]

def localCocycle (d : Request C M i n) : cocycles k (C.f i) n :=
  ⟨values C M d,fun p => sub_low _ (onto C.f M) _ (values_mem C M d p),values_mul C M d⟩

theorem values_inj : Function.Injective (values C M (i := i) (n := n)) := by
  intro d e he
  apply Subtype.ext
  have h : (d.val - e.val).ker = ⊤ := generated (M i).π (M i).onto _ (by
    intro p
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    apply eval_inj _ (onto C.f M)
    exact congrFun he p)
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp h)

def requests (n : ℕ) : (∀ i, Request C M i n) →ₗ[k]
    (∀ i, crossed (C.ρ.comp (T.r i)) (U (q C.f M) n)) where
  toFun d i := ⟨fun x => values C M (d i) (T.e i x),
    (T.lc i).comp (values C M (d i)),fun x => values_mem C M (d i) _,by
      intro x y
      funext g
      simp only [map_mul,values_mul,Pi.add_apply,shift_apply,C.agrees,MonoidHom.comp_apply]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem requests_inj (n : ℕ) : Function.Injective (requests C M n) := by
  intro d e h
  funext i
  apply values_inj C M
  funext p
  obtain ⟨x,rfl⟩ := T.onto i p
  exact congrFun (congrArg Subtype.val (congrFun h i)) x

/-- The factor on the right of a translated group word contributes a
linear functional on the global envelope. -/
theorem reads_of_agrees (a : crossed C.ρ (U (q C.f M) n))
    (v : C.G → k) (hv : ∀ x g, v (g * C.ρ x) - v g = a.val x g)
    (d : ∀ i, Request C M i n)
    (hd : ∀ i x, values C M (d i) (T.e i x) = a.val (T.r i x)) :
    Reads C.f M v := by
  intro i x y
  obtain ⟨t,rfl⟩ := C.onto y
  obtain ⟨ℓ,_,hℓ⟩ := (mem_U _).mp (a.property.2.1 t)
  let X := group (q C.f M) x
  let L : (M i).R →ₗ[k] k := {
    toFun := fun z => v x * (M i).ε z + (d i).val z X + ℓ (X * φ C.f M i z)
    map_add' := by
      intro z z'
      simp only [map_add,mul_add,LinearMap.add_apply]
      abel
    map_smul' := by
      intro c z
      simp only [map_smul,LinearMap.smul_apply,RingHom.id_apply,mul_smul_comm,smul_add] }
  refine ⟨L,fun p => ?_⟩
  obtain ⟨u,rfl⟩ := T.onto i p
  change v x * (M i).ε _ + (d i).val _ (group (q C.f M) x) +
      ℓ (group (q C.f M) x * φ C.f M i _) = _
  rw [Model.ε_group,mul_one,φ_group,← map_mul (group (q C.f M)),hℓ]
  change v x + values C M (d i) (T.e i u) x + _ = _
  rw [hd,C.agrees,← hv,← hv]
  abel

end Envelope
end
end UnitDistance.Ihara.Higher
