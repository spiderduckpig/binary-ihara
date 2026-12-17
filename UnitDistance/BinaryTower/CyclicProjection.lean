module

public import UnitDistance.BinaryTower.CharacterDerivative

@[expose] public section

/-! For a row killed by a marked difference, projecting it and the
derivative of its input to two successive degrees gives a surjection
from a single augmentation quotient. -/
namespace UnitDistance.BinaryTower.SixGrowth
open Module GroupAugmentation LinearMap
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable {G : Type} [Group G] [Fintype G] (χ : Character G)
    (φ : A k G →ₗ[k] V G) {g : G}

def delayed : Prop := ∀ i a, a ∈ power k G i → φ a ∈ W G (i+1)
def annihilates (g : G) : Prop := ∀ a, φ (a * (delta k g-1)) = 0

theorem choose_pair (hχ : χ.val g = 1) (ha : annihilates φ g) (a b : A k G) :
    ∃ c, φ c = φ a ∧ φ (χ.D c) = φ b := by
  let t := b-χ.D a
  have ht : φ (t*delta k g) = φ t := by
    have he := ha t
    rw [mul_sub,mul_one,map_sub,sub_eq_zero] at he
    exact he
  refine ⟨a+t*(delta k g-1),by rw [map_add,ha,add_zero],?_⟩
  rw [map_add,χ.leibniz,χ.marked hχ,map_add,map_add,ha,zero_add,ht]
  unfold t
  rw [map_sub,add_sub_cancel]

def proj (i : ℕ) := (W G i).mkQ.comp φ

def joint (i : ℕ) := (proj φ (i+1)).prod ((proj φ i).comp χ.D)

theorem ranges (hχ : χ.val g = 1) (ha : annihilates φ g) (i : ℕ) :
    LinearMap.range (joint χ φ i) =
      ((LinearMap.range φ).map (W G (i+1)).mkQ).prod ((LinearMap.range φ).map (W G i).mkQ) := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    exact ⟨⟨φ a,⟨_,rfl⟩,rfl⟩,⟨φ (χ.D a),⟨_,rfl⟩,rfl⟩⟩
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x ∈ (LinearMap.range φ).map _ at hx
    change y ∈ (LinearMap.range φ).map _ at hy
    obtain ⟨_,⟨a,rfl⟩,rfl⟩ := hx
    obtain ⟨_,⟨b,rfl⟩,rfl⟩ := hy
    obtain ⟨c,hc,hc'⟩ := choose_pair χ φ hχ ha a b
    exact ⟨c,Prod.ext (congrArg (W G (i+1)).mkQ hc) (congrArg (W G i).mkQ hc')⟩

theorem deep_joint (h : delayed φ) (i : ℕ) :
    power k G i ≤ LinearMap.ker (joint χ φ i) := by
  intro a ha
  apply Prod.ext
  · exact (Submodule.Quotient.mk_eq_zero _).mpr (h i a ha)
  · apply (Submodule.Quotient.mk_eq_zero (W G i)).mpr
    cases i with
    | zero => rw [W_zero]; trivial
    | succ n => exact h n _ (χ.lowers n ha)

theorem product_rank {U V : Type} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (P : Submodule k U) (Q : Submodule k V) :
    finrank k (P.prod Q) = finrank k P + finrank k Q := by
  let e : (P.prod Q) ≃ₗ[k] (P × Q) :=
    { toFun := fun a => (⟨a.val.1,a.property.1⟩,⟨a.val.2,a.property.2⟩)
      invFun := fun a => ⟨(a.1,a.2),a.1.property,a.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq,Module.finrank_prod]

theorem pair_rank (hχ : χ.val g = 1) (ha : annihilates φ g) (h : delayed φ) (i : ℕ) :
    seen (W G) (LinearMap.range φ) (i+1) + seen (W G) (LinearMap.range φ) i ≤
    seen (power k G) ⊤ i := by
  have he := (joint χ φ i).finrank_range_add_finrank_ker
  rw [ranges χ φ hχ ha,product_rank] at he
  have hl := Submodule.finrank_mono (deep_joint χ φ h i)
  have hu := seen_rank (power k G) ⊤ i
  rw [top_inf_eq,finrank_top] at hu
  unfold seen at *
  have he' : (finrank k ↥((LinearMap.range φ).map (W G (i+1)).mkQ) : ℝ) +
      finrank k ↥((LinearMap.range φ).map (W G i).mkQ) + finrank k (power k G i) ≤
      finrank k (A k G) := by exact_mod_cast (by omega :
        finrank k ↥((LinearMap.range φ).map (W G (i+1)).mkQ) +
        finrank k ↥((LinearMap.range φ).map (W G i).mkQ) + finrank k (power k G i) ≤
        finrank k (A k G))
  linarith only [he',hu]

end
end UnitDistance.BinaryTower.SixGrowth
