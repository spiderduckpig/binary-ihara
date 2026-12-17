module

public import UnitDistance.Ihara.IntegralFive
public import UnitDistance.Ihara.GridIntegral

@[expose] public section

/-!
# Coefficient systems on successive intermediate fields

The old field is the image of a linear injection. Multiplication and
division in it give linear operators on the coefficient system.
-/
namespace UnitDistance.Ihara.Seed
open Module Residue
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {M E F : Type} [AddCommGroup M] [Module k M] [Field E] [Algebra k E]
  [Field F] [Algebra F E]

structure Coords (f : M →ₗ[k] E) (S : IntermediateField F E) : Prop where
  inj : Function.Injective f
  range : Set.range f = S

namespace Coords
variable {f : M →ₗ[k] E} {S : IntermediateField F E} (h : Coords f S)

theorem ground {x : E} :
    Coords (rational x).val.toLinearMap (⊥ : IntermediateField (rational x) E) := by
  refine ⟨Subtype.val_injective,?_⟩
  ext a
  exact IntermediateField.mem_bot.symm

include h

theorem mem (z : M) : f z ∈ S := by
  change f z ∈ (S : Set E)
  rw [← h.range]
  exact Set.mem_range_self _

theorem rep {a : E} (ha : a ∈ S) : ∃ z, f z = a := by
  change a ∈ Set.range f
  rw [h.range]
  exact ha

theorem scale {p : E} (hp : p ∈ S) : ∃ u : M →ₗ[k] M, ∀ z, f (u z) = f z * p := by
  choose u hu using fun z => h.rep (S.mul_mem (h.mem z) hp)
  let v : M →ₗ[k] M := {
    toFun := u
    map_add' a b := by apply h.inj; rw [hu,map_add,map_add,hu,hu,add_mul]
    map_smul' r z := by
      apply h.inj
      rw [hu,map_smul,map_smul,hu,RingHom.id_apply,smul_mul_assoc] }
  exact ⟨v,hu⟩

theorem divide {p : E} (hp : p ∈ S) (hne : p ≠ 0) :
    ∃ u : M ≃ₗ[k] M, (∀ z, f (u z) = f z / p) ∧ (∀ z, f (u.symm z) = f z * p) := by
  obtain ⟨u,hu⟩ := h.scale (S.inv_mem hp)
  obtain ⟨v,hv⟩ := h.scale hp
  let e : M ≃ₗ[k] M := {
    u with
    invFun := v
    left_inv := fun z => h.inj (by
      change f (v (u z)) = _
      rw [hv,hu,inv_mul_cancel_right₀ hne])
    right_inv := fun z => h.inj (by
      change f (u (v z)) = _
      rw [hu,hv,mul_inv_cancel_right₀ hne]) }
  exact ⟨e,fun z => (hu z).trans (div_eq_mul_inv _ _).symm,hv⟩

theorem next [CharP E 2] {L : IntermediateField F E} [FiniteDimensional F L]
    (hS : S ≤ L) {y : E} (hy : y ∈ L) (he : y^2+y ∈ S)
    (hi : Function.Injective (row f y)) :
    Coords (row f y) (enlarge S y) := by
  let T := Residue.extend S.toSubalgebra y he
  have hm : ∀ z ∈ T, z ∈ enlarge S y := by
    rintro _ ⟨a,b,rfl⟩
    exact add_mem (le_enlarge S y a.property)
      (mul_mem (le_enlarge S y b.property) (mem_enlarge S y))
  have hL : enlarge S y ≤ L :=
    sup_le hS (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hy))
  have ht : T.IsAlgebraic := by
    intro z hz
    exact ((IsIntegral.of_finite F (⟨z,hL (hm _ hz)⟩ : L)).map L.val).isAlgebraic
  have hle : enlarge S y ≤ ht.toIntermediateField :=
    sup_le (base_le S.toSubalgebra y he) (IntermediateField.adjoin_le_iff.mpr
      (Set.singleton_subset_iff.mpr (gen_mem S.toSubalgebra y he)))
  have hr : Set.range (row f y) = T := range_step S.toSubalgebra h.range y he
  refine ⟨hi,hr.trans ?_⟩
  exact Set.ext fun z => ⟨hm z,fun hz => hle hz⟩

end Coords
end
end UnitDistance.Ihara.Seed
