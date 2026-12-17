module

public import UnitDistance.BinaryTower.RootStep
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.Valuation.LocalRingEquiv

@[expose] public section

/-! Reduction at two precisions in a discrete valuation ring. We keep
all lifts abstract and use ideal membership to change precision. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
set_option autoImplicit false
set_option maxHeartbeats 1090000
noncomputable section

variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

abbrev CutRing (m : ℕ) := R ⧸ (IsLocalRing.maximalIdeal R)^m

variable {R}

def red (m : ℕ) : R →+* CutRing R m := Ideal.Quotient.mk _

theorem red_surj (m : ℕ) : Function.Surjective (red (R:=R) m) :=
  Ideal.Quotient.mk_surjective

theorem red_eq_zero (m : ℕ) (x : R) : red m x = 0 ↔ x ∈ (IsLocalRing.maximalIdeal R)^m :=
  Ideal.Quotient.eq_zero_iff_mem

theorem red_eq (m : ℕ) (x y : R) :
    red m x = red m y ↔ x-y ∈ (IsLocalRing.maximalIdeal R)^m := by
  rw [← sub_eq_zero,← map_sub,red_eq_zero]

theorem red_ord (m : ℕ) (x : R) : red m x = 0 ↔ (m:ℕ∞) ≤ addVal R x := by
  rw [red_eq_zero,mem_maximalIdeal_pow_iff_addVal_ge]

theorem red_ne (m : ℕ) (x : R) : red m x ≠ 0 ↔ addVal R x < (m:ℕ∞) := by
  rw [ne_eq,red_ord,not_le]

theorem red_ext {S : Type*} [Semiring S] {m : ℕ} {f g : CutRing R m →+* S}
    (h : ∀ x, f (red m x) = g (red m x)) : f = g := by
  apply RingHom.ext
  intro a
  obtain ⟨x,rfl⟩ := red_surj _ a
  exact h x

variable {m n : ℕ}

def dropTo (h : n ≤ m) : CutRing R m →+* CutRing R n :=
  Ideal.Quotient.lift _ (red n) (fun x hx =>
    (red_eq_zero _ x).mpr (Ideal.pow_le_pow_right h hx))

@[simp] theorem drop_red (h : n ≤ m) (x : R) :
    dropTo h (red m x) = red n x := rfl

theorem red_weaken (h : n ≤ m) {x y : R} (he : red m x = red m y) :
    red n x = red n y := congrArg (dropTo h) he

def through (m : ℕ) (e : R ≃+* R) : CutRing R m →+* CutRing R m :=
  Ideal.Quotient.lift _ ((red m).comp e.toRingHom) fun x hx =>
    (red_eq_zero _ _).mpr ((ringEquiv_mem_maximalIdeal_pow_iff e m x).mpr hx)

@[simp] theorem through_red (m : ℕ) (e : R ≃+* R) (x : R) :
    through m e (red m x) = red m (e x) := rfl

theorem red_dvd {x y : R} (h : x ∣ y) (hx : red n x = 0) : red n y = 0 := by
  obtain ⟨z,rfl⟩ := h
  rw [map_mul,hx,zero_mul]

theorem red_factor {x y : R} (h : red (n+n) (x*y) = 0)
    (hy : red n y ≠ 0) : red n x = 0 := by
  rw [red_ord,Nat.cast_add,addVal_mul] at h
  rw [red_ne] at hy
  rw [red_ord]
  exact le_of_not_gt fun hx => h.not_gt (ENat.add_lt_add hx hy)

end
end UnitDistance.BinaryTower.Ramification.Compare
