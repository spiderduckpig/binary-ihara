module

public import UnitDistance.Ihara.SeedBasis
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

/-!
# Realizing every local solution as a global embedding

The paired evaluations form a ring. Uniqueness of coordinates in the
first component makes the second component a ring homomorphism on the
whole seed, specified on the rational field and all five generators.
-/
namespace UnitDistance.Ihara.Seed
open Residue
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 2300
variable {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L]
  {x : K} {t : L}

abbrev gen (x : K) : rational x := IntermediateField.AdjoinSimple.gen k x

def specialize (h : Transcendental k x) (g : Transcendental k t) : rational x →ₐ[k] L :=
  (rational t).val.comp (((RatFunc.algEquivOfTranscendental x h).symm.trans
    (RatFunc.algEquivOfTranscendental t g)).toAlgHom)

theorem specialize_gen (h : Transcendental k x) (g : Transcendental k t) :
    specialize h g (gen x) = t := by
  change ((RatFunc.algEquivOfTranscendental t g)
    ((RatFunc.algEquivOfTranscendental x h).symm (gen x)) : L) = t
  rw [gen,RatFunc.algEquivOfTranscendental_symm_gen,RatFunc.algEquivOfTranscendental_X]

def rationalIn (M : IntermediateField (rational x) K) (z : rational x) : M :=
  ⟨z.val, M.algebraMap_mem z⟩

namespace Roots
variable [CharP K 2] [CharP L 2]
variable (u : Roots x) (v : Roots t)

structure Embedding (u : Roots x) (v : Roots t) (f : rational x →ₐ[k] L) where
  apply : u.baseField →+* L
  scalar : ∀ z, apply (rationalIn u.baseField z) = f z
  y : apply ⟨u.y,u.y_mem⟩ = v.y
  e : apply ⟨u.ze,u.original_mem.2.1⟩ = v.ze
  a : apply ⟨u.z0,u.original_mem.2.2.1⟩ = v.z0
  b : apply ⟨u.z1,u.original_mem.2.2.2.1⟩ = v.z1
  c : apply ⟨u.z2,u.original_mem.2.2.2.2⟩ = v.z2
  coordinates : ∀ z, apply (u.encode z) = five f v.y v.ze v.z0 v.z1 v.z2 z

theorem embedding (h : Transcendental k x) (f : rational x →ₐ[k] L) (hf : f (gen x) = t) :
    Nonempty (Embedding u v f) := by
  let g := (rational x).val.prod f
  have hx : (x,t) ∈ g.range := ⟨gen x,Prod.ext rfl hf⟩
  have hv : ((D x)⁻¹,(D t)⁻¹) ∈ g.range := by
    refine ⟨(D (gen x))⁻¹,Prod.ext rfl ?_⟩
    change f (D (gen x))⁻¹ = (D t)⁻¹
    simp [D,hf]
  obtain ⟨T,hT,hg,hy,he,ha,hb,hc⟩ := (u.table.product v.table).range g.range
    (f:=g) rfl hx hv
  let image (q : Block (rational x)) := five f v.y v.ze v.z0 v.z1 v.z2 q
  let w (z : u.baseField) := image ((u.basis h).symm z)
  have compute (q : Block (rational x)) : w (u.encode q) = image q :=
    congrArg image ((u.basis h).symm_apply_apply q)
  have graph (z : u.baseField) (l : L) : (z.val,l) ∈ T ↔ w z = l := by
    obtain ⟨q,rfl⟩ := u.onto z
    rw [compute]
    change (u.form q,l) ∈ (T : Set (K × L)) ↔ _
    rw [← hT]
    constructor
    · rintro ⟨q',h'⟩
      have he' : q' = q := u.form_inj h (congrArg Prod.fst h')
      subst q'
      exact congrArg Prod.snd h'
    · rintro rfl
      exact ⟨q,rfl⟩
  have member (z : u.baseField) : (z.val,w z) ∈ T := (graph _ _).mpr rfl
  let e : u.baseField →+* L := {
    toFun := w
    map_one' := (graph _ _).mp T.one_mem
    map_zero' := (graph _ _).mp T.zero_mem
    map_add' a b := (graph _ _).mp (T.add_mem (member a) (member b))
    map_mul' a b := (graph _ _).mp (T.mul_mem (member a) (member b)) }
  exact ⟨⟨e,fun z => (graph _ _).mp (hg ⟨z,rfl⟩),(graph _ _).mp hy,(graph _ _).mp he,
    (graph _ _).mp ha,(graph _ _).mp hb,(graph _ _).mp hc,compute⟩⟩

def atSolution (h : Transcendental k x) (g : Transcendental k t) :
    Embedding u v (specialize h g) :=
  Classical.choice (u.embedding v h _ (specialize_gen h g))

end Roots
end
end UnitDistance.Ihara.Seed
