module

public import UnitDistance.BinaryTower.TenTail
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-! Differential operators indexed by the entire graded dual of a group
algebra. An operator of order j drops the filtration by at most j,
for an arbitrary group homomorphism. -/
namespace UnitDistance.BinaryTower.Induce
open GroupAugmentation Module Finset
open TenGrowth (k layer)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

variable {U G : Type} [Group U] [Group G]
abbrev Form (U : Type) [Group U] := A k U →ₗ[k] k

def read (f : U →* G) (φ : Form U) : A k U →ₗ[k] A k G :=
  (Finsupp.linearCombination k (fun g => φ (delta k g) • delta k (f g))).comp
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

variable (f : U →* G)

theorem read_delta (φ : Form U) (u : U) :
    read f φ (delta k u) = φ (delta k u) • delta k (f u) := by
  simp [read,delta]

theorem read_zero (x : A k U) : read f 0 x = 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single g c =>
    rw [show MonoidAlgebra.single g c = c • delta k g by simp [delta],map_smul,read_delta]
    simp

theorem read_diff (φ : Form U) (g : U) (x : A k U) :
    read f φ (x*(delta k g-1)) =
      read f φ x * (delta k (f g)-1) +
        read f (φ.comp (rightMul k U (delta k g-1))) x * delta k (f g) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul,map_add,hx,hy,map_add,map_add,add_mul,add_mul,add_add_add_comm]
  | single u c =>
    rw [show MonoidAlgebra.single u c = c • delta k u by simp [delta],smul_mul_assoc,
      map_smul,map_smul,map_smul,smul_mul_assoc,smul_mul_assoc,← smul_add]
    congr 1
    rw [mul_sub,mul_one,delta_mul,map_sub,read_delta,read_delta,read_delta,
      LinearMap.comp_apply]
    change _ = _ + φ (delta k u * (delta k g - 1)) • delta k (f u) * delta k (f g)
    simp only [mul_sub,mul_one,delta_mul,map_sub,map_mul,smul_mul_assoc,sub_smul,sub_mul]
    abel

theorem order {n j : ℕ} {φ : Form U} (hf : power k U (j+1) ≤ LinearMap.ker φ) :
    power k U n ≤ (power k G (n-j)).comap (read f φ) := by
  induction n generalizing j φ with
  | zero => rw [Nat.zero_sub]; intro x _; trivial
  | succ n ih =>
    rw [power_succ_eq_generatorImage k U (id : U → U)
      (by simp [Subgroup.closure_univ]),generatorImage]
    apply iSup_le
    intro g
    rintro _ ⟨x,hx,rfl⟩
    change read f φ (x*(delta k g-1)) ∈ power k G (n+1-j)
    rw [read_diff]
    apply Submodule.add_mem
    · exact power_antitone k G (by omega : n+1-j ≤ n-j+1)
        (mul_mem_succ k G (ih hf hx) (by simp))
    · apply mul_mem_right
      cases j with
      | zero =>
        have he : φ.comp (rightMul k U (delta k g-1)) = 0 := by
          apply LinearMap.ext
          intro x
          exact LinearMap.mem_ker.mp (hf (mul_mem_succ k U
            (show x ∈ power k U 0 by trivial) (by simp : augmentation k U (delta k g-1) = 0)))
        rw [he, read_zero]
        exact Submodule.zero_mem _
      | succ j =>
        have he : power k U (j+1) ≤ LinearMap.ker (φ.comp (rightMul k U (delta k g-1))) :=
          fun x hx => hf (mul_mem_succ k U hx (by simp : augmentation k U (delta k g-1) = 0))
        rw [Nat.add_sub_add_right]
        exact ih he hx

end
end UnitDistance.BinaryTower.Induce
