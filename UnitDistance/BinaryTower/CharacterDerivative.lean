module

public import UnitDistance.BinaryTower.DeepCost
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-!
# Derivations from characters of a finite group

For an additive binary character χ, put D(g)=χ(g)g. The product rule
lowers the augmentation filtration by at most one. If χ(g)=1 then
D(g−1) has constant term one.
-/
namespace UnitDistance.BinaryTower.SixGrowth
open Module GroupAugmentation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

variable {G : Type} [Group G]

structure Character (G : Type) [Group G] where
  val : G → k
  add : ∀ g h, val (g*h) = val g + val h

namespace Character
variable (χ : Character G)

def D : A k G →ₗ[k] A k G :=
  (Finsupp.linearCombination k (fun g => χ.val g • delta k g)).comp
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem deltaD (g : G) : χ.D (delta k g) = χ.val g • delta k g := by simp [D,delta]

theorem one : χ.D 1 = 0 := by
  have he := χ.add 1 1
  rw [one_mul] at he
  have hz : χ.val 1 = 0 := by simpa only [show ∀ a : k, a+a=0 by decide +kernel] using he
  rw [← delta_one k (G:=G),deltaD,hz,zero_smul]

theorem marked {g : G} (h : χ.val g = 1) :
    χ.D (delta k g-1) = delta k g := by rw [map_sub,one,deltaD,h,one_smul,sub_zero]

theorem leibniz (a b : A k G) : χ.D (a*b) = χ.D a*b + a*χ.D b := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul,map_add,hx,hy,map_add,add_mul,add_mul,add_add_add_comm]
  | single g c =>
    rw [show MonoidAlgebra.single g c=c • delta k g by simp [delta],smul_mul_assoc,
      map_smul,map_smul,smul_mul_assoc,smul_mul_assoc,← smul_add]
    congr 1
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,mul_add,mul_add,add_add_add_comm]
    | single h d =>
      rw [show MonoidAlgebra.single h d=d • delta k h by simp [delta],mul_smul_comm,
        map_smul,map_smul,mul_smul_comm,mul_smul_comm,← smul_add,delta_mul,deltaD,
        deltaD,deltaD,smul_mul_assoc,mul_smul_comm,delta_mul,χ.add,add_smul]

theorem lowers (n : ℕ) {a : A k G} (ha : a ∈ power k G (n+1)) :
    χ.D a ∈ power k G n := by
  induction n generalizing a with
  | zero => trivial
  | succ n ih =>
    rw [power] at ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,ha,b,hb,rfl⟩ := hx
      rw [leibniz]
      exact Submodule.add_mem _ (mul_mem_succ k G (ih ha) hb) (mul_mem_right k G _ _ _ ha)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end Character
end
end UnitDistance.BinaryTower.SixGrowth
