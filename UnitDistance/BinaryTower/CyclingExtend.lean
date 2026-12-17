module

public import UnitDistance.BinaryTower.CyclingTensor
public import UnitDistance.BinaryTower.FusionCovariant
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

/-! Scalar extension of the finite crossed algebras. A matrix coefficient in each of two commuting copies gives one scalar functional on the full tensor square. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
abbrev Ext (M R : Type) [Field M] [Algebra k M] [Ring R] [Algebra k R] := M ⊗[k] R

variable {R S : Type} [Ring R] [Algebra k R] [Ring S] [Algebra k S]
    (M : Type) [Field M] [Algebra k M]

def coeR (R : Type) [Ring R] [Algebra k R] : R →ₐ[k] Ext M R :=
  Algebra.TensorProduct.includeRight

def expand (φ : R →ₐ[k] S) : Ext M R →ₐ[M] Ext M S :=
  Algebra.TensorProduct.map (.id M M) φ

theorem expand_single (φ : R →ₐ[k] S) (r : R) :
    expand M φ (coeR M R r) = coeR M S (φ r) := rfl

variable {M}

theorem commutes (x y : Ext M R) :
    Commute (expand M (inL R) x) (expand M (inR R) y) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact hx.add_left hy
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add]; exact hy.add_right hz
    | tmul b y =>
      change (a ⊗ₜ[k] inL R x)*(b ⊗ₜ[k] inR R y) = (b ⊗ₜ[k] inR R y)*(a ⊗ₜ[k] inL R x)
      rw [Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
        (apart x y).eq,mul_comm a]

def extendForm (f : R →ₗ[k] M) : Ext M R →ₗ[M] M :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton M _ f)

theorem extendForm_tmul (f : R →ₗ[k] M) (a : M) (x : R) :
    extendForm f (a ⊗ₜ[k] x) = a * f x := rfl

def restrictForm (f : Ext M R →ₗ[M] M) : R →ₗ[k] M :=
  (f.restrictScalars k).comp (coeR M R).toLinearMap

def pairForm (f g : Ext M R →ₗ[M] M) : Ext M (R ⊗[k] R) →ₗ[M] M :=
  extendForm ((LinearMap.mul' k M).comp
    (TensorProduct.map (restrictForm f) (restrictForm g)))

theorem single (a : M) (x : R) : a ⊗ₜ[k] x = a • coeR M R x := by
  change a ⊗ₜ[k] x = a • ((1:M) ⊗ₜ[k] x)
  rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]

theorem paired_value (f g : Ext M R →ₗ[M] M) (x y : Ext M R) :
    pairForm f g (expand M (inL R) x * expand M (inR R) y) = f x * g y := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,add_mul,map_add,hx,hy,map_add,add_mul]
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add,mul_add,map_add,hy,hz,map_add,mul_add]
    | tmul b y =>
      change pairForm f g ((a ⊗ₜ[k] inL R x)*(b ⊗ₜ[k] inR R y)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul,
        show inL R x * inR R y = x ⊗ₜ[k] y by
          change (x ⊗ₜ[k] (1:R))*((1:R) ⊗ₜ[k] y) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul],pairForm,extendForm_tmul]
      change a*b*(f (coeR M R x)*g (coeR M R y)) = _
      rw [single a x,single b y,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      ring

end

end UnitDistance.BinaryTower.Presentation.Cycling
