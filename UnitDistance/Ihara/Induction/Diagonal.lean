module

public import UnitDistance.GroupAugmentationGenerators
public import UnitDistance.Ihara.Ranks.Dimensions
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Diagonal change of variables for a filtered algebra map

We use the realization of the tensor product via the dual of the local group
algebra, as in BinaryTower.ReadOrder and BinaryTower.Diagonal. On a group
element g, evaluation against φ gives φ(g) ρ(g). Only the local algebra
requires a group basis. In particular ρ can have a nonzero kernel.
-/

namespace UnitDistance.Ihara.Induction
open GroupAugmentation Ranks Module Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {k P B ι : Type} [Field k] [Group P] [Ring B] [Algebra k B]

abbrev Form (k P : Type) [Field k] [Group P] := A k P →ₗ[k] k

/-- Evaluation of the second factor of the group diagonal. -/
def inspect (φ : Form k P) : A k P →ₗ[k] A k P :=
  (Finsupp.linearCombination k (fun g => φ (delta k g) • delta k g)).comp
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem inspect_delta (φ : Form k P) (u : P) :
    inspect φ (delta k u) = φ (delta k u) • delta k u := by
  simp [inspect,delta]

theorem inspect_zero (x : A k P) : inspect 0 x = 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single g c =>
    rw [show MonoidAlgebra.single g c = c • delta k g by simp [delta],map_smul,inspect_delta]
    simp

theorem inspect_diff (φ : Form k P) (g : P) (x : A k P) :
    inspect φ (x*(delta k g-1)) =
      inspect φ x * (delta k g-1) +
        inspect (φ.comp (rightMul k P (delta k g-1))) x * delta k g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul,map_add,hx,hy,map_add,map_add,add_mul,add_mul,add_add_add_comm]
  | single u c =>
    rw [show MonoidAlgebra.single u c = c • delta k u by simp [delta],smul_mul_assoc,
      map_smul,map_smul,map_smul,smul_mul_assoc,smul_mul_assoc,← smul_add]
    congr 1
    rw [mul_sub,mul_one,delta_mul,map_sub,inspect_delta,inspect_delta,inspect_delta,
      LinearMap.comp_apply]
    change _ = _ + φ (delta k u * (delta k g - 1)) • delta k u * delta k g
    simp only [mul_sub,mul_one,delta_mul,map_sub,smul_mul_assoc,sub_smul,sub_mul]
    abel

theorem inspect_order {n j : ℕ} {φ : Form k P} (hf : power k P (j+1) ≤ LinearMap.ker φ) :
    power k P n ≤ (power k P (n-j)).comap (inspect φ) := by
  induction n generalizing j φ with
  | zero => rw [Nat.zero_sub]; intro x _; trivial
  | succ n ih =>
    rw [power_succ_eq_generatorImage k P (id : P → P)
      (by simp [Subgroup.closure_univ]),generatorImage]
    apply iSup_le
    intro g
    rintro _ ⟨x,hx,rfl⟩
    change inspect φ (x*(delta k g-1)) ∈ power k P (n+1-j)
    rw [inspect_diff]
    apply Submodule.add_mem
    · exact power_antitone k P (by omega : n+1-j ≤ n-j+1)
        (mul_mem_succ k P (ih hf hx) (by simp))
    · apply mul_mem_right
      cases j with
      | zero =>
        have he : φ.comp (rightMul k P (delta k g-1)) = 0 := by
          apply LinearMap.ext
          intro x
          exact LinearMap.mem_ker.mp (hf (mul_mem_succ k P
            (show x ∈ power k P 0 by trivial) (by simp : augmentation k P (delta k g-1) = 0)))
        rw [he, inspect_zero]
        exact Submodule.zero_mem _
      | succ j =>
        have he : power k P (j+1) ≤ LinearMap.ker (φ.comp (rightMul k P (delta k g-1))) :=
          fun x hx => hf (mul_mem_succ k P hx (by simp : augmentation k P (delta k g-1) = 0))
        rw [Nat.add_sub_add_right]
        exact ih he hx

theorem inspect_add (x : A k P) (φ ψ : Form k P) :
    inspect (φ+ψ) x = inspect φ x + inspect ψ x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy,map_add,map_add,add_add_add_comm]
  | single g c =>
    rw [show MonoidAlgebra.single g c = c • delta k g by simp [delta]]
    simp only [map_smul,inspect_delta,LinearMap.add_apply,add_smul,smul_add]

theorem inspect_smul (x : A k P) (c : k) (φ : Form k P) :
    inspect (c • φ) x = c • inspect φ x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy,map_add,smul_add]
  | single g a =>
    rw [show MonoidAlgebra.single g a = a • delta k g by simp [delta]]
    simp only [map_smul,inspect_delta,LinearMap.smul_apply,smul_assoc]
    rw [smul_comm a c]

abbrev Grid (k P B ι : Type) [Field k] [Group P] [Ring B] [Algebra k B] :=
  Form k P →ₗ[k] (ι → B)

/-- Test the total filtration by all functionals of order at most j. -/
def box (P ι : Type) [Group P] (F : ℕ → Submodule k B) (n : ℕ) :
    Submodule k (Grid k P B ι) where
  carrier := {z | ∀ (j : ℕ) (φ : Form k P), power k P (j+1) ≤ LinearMap.ker φ →
    z φ ∈ W F (n-j)}
  zero_mem' _ _ _ := Submodule.zero_mem _
  add_mem' hx hy j φ hφ := Submodule.add_mem _ (hx j φ hφ) (hy j φ hφ)
  smul_mem' c _ hx j φ hφ := Submodule.smul_mem _ c (hx j φ hφ)

variable (ρ : A k P →ₐ[k] B)

def diagonal (b : B) (x : ι → A k P) : Grid k P B ι where
  toFun φ j := b * ρ (inspect φ (x j))
  map_add' φ ψ := by
    funext j
    change b * ρ (inspect (φ+ψ) (x j)) = _ + _
    rw [inspect_add,map_add,mul_add]
  map_smul' c φ := by
    funext j
    change b * ρ (inspect (c • φ) (x j)) = c • (b * ρ (inspect φ (x j)))
    rw [inspect_smul,map_smul,mul_smul_comm]

/-- Send b ⊗ (g eⱼ) to bρ(g) eⱼ ⊗ g. -/
def twist : B →ₗ[k] (ι → A k P) →ₗ[k] Grid k P B ι where
  toFun b :=
    { toFun := diagonal ρ b
      map_add' x y := by
        apply LinearMap.ext; intro φ; funext j
        change b * ρ (inspect φ (x j + y j)) = _ + _
        rw [map_add,map_add,mul_add]; rfl
      map_smul' r x := by
        apply LinearMap.ext; intro φ; funext j
        change b * ρ (inspect φ (r • x j)) = r • (b * ρ (inspect φ (x j)))
        rw [map_smul,map_smul,mul_smul_comm] }
  map_add' a b := by
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro φ; funext j
    exact add_mul a b (ρ (inspect φ (x j)))
  map_smul' c a := by
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro φ; funext j
    exact smul_mul_assoc c a (ρ (inspect φ (x j)))

/-- The B-span of the images of L. -/
def extended (L : Submodule k (ι → A k P)) : Submodule k (ι → B) :=
  ⨆ x ∈ L, row k (ρ ∘ x)

/-- Image of the tensor product of S and L under the diagonal twist. -/
def bundle (S : Submodule k B) (L : Submodule k (ι → A k P)) :
    Submodule k (Grid k P B ι) :=
  Submodule.span k {z | ∃ b ∈ S, ∃ x ∈ L, twist ρ b x = z}

theorem total_degree {F : ℕ → Submodule k B} (hF : Filtered F)
    (hρ : ∀ n, ∀ a ∈ power k P n, ρ a ∈ F n)
    {b : B} {i n : ℕ} (hb : b ∈ F i) {x : ι → A k P}
    (hx : x ∈ W (power k P) (n-i)) : twist ρ b x ∈ box P ι F n := by
  intro j φ hφ r _
  change b * ρ (inspect φ (x r)) ∈ F (n-j)
  exact hF.anti (by omega : n-j ≤ i+(n-i-j))
    (hF.mul hb (hρ _ _ (inspect_order (n:=n-i) hφ (hx r trivial))))

end
end UnitDistance.Ihara.Induction
