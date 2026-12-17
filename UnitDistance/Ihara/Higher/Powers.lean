module

public import UnitDistance.GroupAugmentationGenerators
public import UnitDistance.GroupAugmentationNilpotence
public import UnitDistance.Ihara.Ranks.Basic
public import Ihara.Restriction

@[expose] public section

/-!
# The augmentation filtration after extending the coefficient field

The truncation is chosen using the order of the global group. In particular
it does not depend on the field containing the local matrix entries.
-/
namespace UnitDistance.Ihara.Higher
open UnitDistance.GroupAugmentation Module
open _root_.Ihara
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {k G B : Type} [Field k] [Group G] [Ring B] [Algebra k B]

def basisMonoid (k G : Type) [Field k] [Group G] : G →* A k G where
  toFun := GroupAugmentation.delta k
  map_one' := rfl
  map_mul' _ _ := (delta_mul k G _ _).symm

section
variable (k G) [Algebra (ZMod 2) k]

def extend : A (ZMod 2) G →ₐ[ZMod 2] A k G :=
  MonoidAlgebra.lift _ _ _ (basisMonoid k G)

theorem extend_basis (g : G) :
    extend k G (GroupAugmentation.delta (ZMod 2) g) = GroupAugmentation.delta k g := by
  simp [extend,GroupAugmentation.delta,basisMonoid]
  rfl

theorem extend_span (n : ℕ) :
    power k G n ≤ Submodule.span k (extend k G '' (power (ZMod 2) G n : Set _)) := by
  induction n with
  | zero =>
    intro a htop
    clear htop
    induction a using MonoidAlgebra.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add _ _ hx hy => exact Submodule.add_mem _ hx hy
    | single g c =>
      rw [show MonoidAlgebra.single g c = c • GroupAugmentation.delta k g by
        simp [GroupAugmentation.delta]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_,by trivial,extend_basis k G g⟩)
  | succ n ih =>
    rw [power_succ_eq_generatorImage k G (fun g : G => g) (by simp)]
    apply iSup_le
    intro g
    rintro _ ⟨a,ha,rfl⟩
    change a * (GroupAugmentation.delta k g - 1) ∈ _
    have h := ih ha
    clear ha
    induction h using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨z,hz,rfl⟩ := ha
      exact Submodule.subset_span
        ⟨z * (GroupAugmentation.delta (ZMod 2) g - 1),
          mul_mem_succ (ZMod 2) G hz (by simp), by rw [map_mul,map_sub,map_one,extend_basis]⟩
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem terminal [Finite G] (hp : IsPGroup 2 G) {m : ℕ} (hm : Nat.card G ≤ m) :
    power k G m = ⊥ := by
  apply le_bot_iff.mp
  refine (extend_span k G m).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨a,ha,rfl⟩
  have hz : a = 0 := (Submodule.mem_bot _).mp
    (show a ∈ (⊥ : Submodule (ZMod 2) (A (ZMod 2) G)) by
      rwa [← power_eq_bot_of_card_le G 2 hp m hm])
  simp [hz]

end

variable (q : A k G →ₐ[k] B)

def F (n : ℕ) : Submodule k B := (power k G n).map q.toLinearMap

theorem filtered (hq : Function.Surjective q) : Ranks.Filtered (F q) where
  anti := fun _ _ h => Submodule.map_mono (power_antitone k G h)
  whole := by
    apply top_unique
    intro x _
    obtain ⟨u,rfl⟩ := hq x
    exact ⟨u,trivial,rfl⟩
  mul := by
    rintro i j x y ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a*b,mul_mem_add k G ha hb,map_mul q a b⟩

theorem F_terminal [Algebra (ZMod 2) k] [Finite G] (hp : IsPGroup 2 G)
    {m : ℕ} (hm : Nat.card G ≤ m) : F q m = ⊥ := by
  rw [F,terminal k G hp hm,Submodule.map_bot]

def group : G →* B := q.toMonoidHom.comp (basisMonoid k G)

theorem basis_eq (g : G) : q (GroupAugmentation.delta k g) = group q g := rfl

theorem F_diff (g : G) : group q g - 1 ∈ F q 1 :=
  ⟨GroupAugmentation.delta k g - 1, by simp [power_one],by simp [basis_eq q]⟩

theorem F_step {n : ℕ} {W : Submodule k B}
    (h : ∀ a ∈ F q n, ∀ g, a * (group q g - 1) ∈ W) : F q (n+1) ≤ W := by
  rw [F,power_succ_eq_generatorImage k G (fun g : G => g) (by simp)]
  apply Submodule.map_le_iff_le_comap.mpr
  apply iSup_le
  intro g
  rintro _ ⟨u,hu,rfl⟩
  change q (u * (GroupAugmentation.delta k g - 1)) ∈ W
  rw [map_mul,map_sub,map_one,basis_eq]
  exact h _ ⟨u,hu,rfl⟩ g

theorem generated (hq : Function.Surjective q) (W : Submodule k B)
    (hg : ∀ g, group q g ∈ W) : W = ⊤ := by
  apply top_unique
  intro x htop
  clear htop
  obtain ⟨a,rfl⟩ := hq x
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact W.zero_mem
  | add a b ha hb => rw [map_add]; exact W.add_mem ha hb
  | single g c =>
    rw [show MonoidAlgebra.single g c = c • GroupAugmentation.delta k g by
      simp [GroupAugmentation.delta],map_smul]
    exact W.smul_mem _ (hg g)

end
end UnitDistance.Ihara.Higher
