module

public import UnitDistance.Ihara.ChartValues
public import Mathlib.Order.Filter.AtTopBot.Finite

@[expose] public section

/-!
# Principal parts for a finite family of valued extension fields

The individual value groups can be different. We only need the pole
of the coordinate to clear each individual denominator in the family.
-/
namespace UnitDistance.Ihara.Curve
open LinearMap Filter
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {K : Type} [Field K] [Algebra F K]

/-- Any field embedding in characteristic two is linear over the prime field. -/
def overF {A L : Type} [CommRing A] [Algebra F A] [CommRing L] [Algebra F L]
    (f : A →+* L) : A →ₐ[F] L where
  __ := f
  commutes' c := by
    change f (algebraMap F A c) = algebraMap F L c
    obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [map_natCast,map_natCast,map_natCast]

structure Place (K : Type) [Field K] where
  L : Type
  [field : Field L]
  [base : Algebra F L]
  Γ : Type
  [values : LinearOrderedCommGroupWithZero Γ]
  ν : Valuation L Γ
  loc : K →+* L

attribute [instance] Place.field Place.base Place.values

namespace Place
variable (v : Place K)

def whole : Subalgebra F v.L where
  carrier := {z | v.ν z ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := fun hx hy => v.ν.map_add_le hx hy
  mul_mem' := by
    intro x y hx hy
    change v.ν (x*y) ≤ 1
    rw [map_mul]
    exact mul_le_one₀ hx zero_le hy
  algebraMap_mem' := Series.bit_le_one v.ν

abbrev B := v.whole.toSubmodule
abbrev W := v.L ⧸ v.B
abbrev part := v.B.mkQ

theorem part_zero (x : v.L) : v.part x = 0 ↔ v.ν x ≤ 1 :=
  Submodule.Quotient.mk_eq_zero _

theorem part_eq (x y : v.L) : v.part x = v.part y ↔ v.ν (x-y) ≤ 1 :=
  Submodule.Quotient.eq _

structure Pole (t : K) : Prop where
  large : 1 < v.ν (v.loc t)
  clear : ∀ x : v.L, ∀ᶠ n : ℕ in atTop, v.ν (v.loc t⁻¹ ^ n * x) ≤ 1

namespace Pole
variable {v : Place K} {t : K} (h : v.Pole t)
include h

theorem nonzero : v.loc t ≠ 0 := v.ν.ne_zero_iff.mp (zero_lt_one.trans h.large).ne'

theorem small : v.ν (v.loc t⁻¹) < 1 := by
  rw [map_inv₀,map_inv₀]
  exact inv_lt_one_of_one_lt₀ h.large

theorem regular {x : K} (hx : x ∈ other t) : v.ν (v.loc x) ≤ 1 := by
  let u : Valuation K v.Γ := v.ν.comap v.loc
  exact bound_normalization u (s:={t⁻¹})
    (fun y hy => (Set.mem_singleton_iff.mp hy).symm ▸ h.small.le) hx

def lower : v.W →ₗ[F] v.W := v.B.mapQ v.B (LinearMap.mulLeft F (v.loc t⁻¹)) (by
  intro z hz
  change v.ν (v.loc t⁻¹ * z) ≤ 1
  rw [map_mul]
  exact mul_le_one₀ h.small.le zero_le hz)

theorem lower_apply (x : v.L) : h.lower (v.part x) = v.part (v.loc t⁻¹ * x) := rfl

theorem lower_pow (x : v.L) (n : ℕ) :
    (h.lower^n) (v.part x) = v.part (v.loc t⁻¹ ^ n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih,h.lower_apply,pow_succ',mul_assoc]

theorem lower_onto : Function.Surjective h.lower := by
  intro x
  obtain ⟨y,rfl⟩ := v.B.mkQ_surjective x
  exact ⟨v.part (v.loc t*y),by rw [h.lower_apply,map_inv₀,inv_mul_cancel_left₀ h.nonzero]⟩

theorem lower_nilpotent (x : v.W) : ∀ᶠ n : ℕ in atTop, (h.lower^n) x = 0 := by
  obtain ⟨y,rfl⟩ := v.B.mkQ_surjective x
  exact (h.clear y).mono fun n hn => (h.lower_pow y n).trans ((v.part_zero _).mpr hn)

end Pole

variable {ι : Type} (P : ι → Place K)

abbrev Space := ∀ i, (P i).W

def read : K →ₗ[F] Space P :=
  LinearMap.pi fun i => (P i).part.comp (overF (P i).loc).toLinearMap

theorem read_apply (x : K) (i : ι) : read P x i = (P i).part ((P i).loc x) := rfl

theorem read_zero (x : K) :
    read P x = 0 ↔ ∀ i, (P i).ν ((P i).loc x) ≤ 1 := by
  exact ⟨fun h i => ((P i).part_zero _).mp (congrFun h i),
    fun h => funext (fun i => ((P i).part_zero _).mpr (h i))⟩

variable {P : ι → Place K} {t : K} (hp : ∀ i, (P i).Pole t)

def lowerAll : Space P →ₗ[F] Space P :=
  LinearMap.piMap fun i => (hp i).lower

theorem lowerAll_pow (x : Space P) (n : ℕ) (i : ι) :
    ((lowerAll hp)^n) x i = (((hp i).lower)^n) (x i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    exact congrArg (hp i).lower ih

def parts [Finite ι]
    (h : ∀ z ∈ overlap t, (∀ i, (P i).ν ((P i).loc z) ≤ 1) → z ∈ other t)
    (hf : FiniteDimensional F (Space P ⧸ (affine t).map (read P))) :
    Parts t (Space P) where
  read := read P
  lower := lowerAll hp
  shift z := by
    funext i
    change (hp i).lower ((P i).part ((P i).loc z)) = (P i).part ((P i).loc (t⁻¹*z))
    rw [Pole.lower_apply,map_mul (P i).loc]
  onto x := by
    choose y hy using fun i => (hp i).lower_onto (x i)
    exact ⟨y,funext hy⟩
  nilpotent x := by
    have all : ∀ᶠ n : ℕ in atTop, ∀ i, (((hp i).lower)^n) (x i) = 0 :=
      eventually_all.mpr fun i => (hp i).lower_nilpotent (x i)
    obtain ⟨n,hn⟩ := all.exists
    exact ⟨n,funext fun i => (lowerAll_pow hp x n i).trans (hn i)⟩
  kernel z hz := by
    rw [read_zero]
    exact ⟨h z hz,fun h' i => (hp i).regular h'⟩
  finite := hf

end Place
end
end UnitDistance.Ihara.Curve
