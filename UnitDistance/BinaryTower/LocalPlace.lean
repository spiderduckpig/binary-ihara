module

public import UnitDistance.BinaryTower.MatrixCross

@[expose] public section

/-! Equal-characteristic local fields with a fixed uniformizer and
the coefficientwise lift of arithmetic Frobenius. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates.Place
open PowerSeries FiniteField
set_option autoImplicit false
set_option maxHeartbeats 940000
noncomputable section

variable {B C D : Type} [Field B] [Field C] [Field D]

def change (f : B →+* C) : Laurent B →+* Laurent C :=
  IsFractionRing.lift (g:=(algebraMap (PowerSeries C) (Laurent C)).comp (PowerSeries.map f))
    ((IsFractionRing.injective (PowerSeries C) (Laurent C)).comp (PowerSeries.map_injective f f.injective))

theorem change_base (f : B →+* C) (a : PowerSeries B) :
    change f (algebraMap (PowerSeries B) (Laurent B) a) =
    algebraMap (PowerSeries C) (Laurent C) (PowerSeries.map f a) := by
  rw [change,IsFractionRing.lift_algebraMap]
  rfl

theorem change_comp (f : B →+* C) (g : C →+* D) :
    (change g).comp (change f) = change (g.comp f) := by
  apply IsFractionRing.ringHom_ext (A:=PowerSeries B)
  intro a
  rw [RingHom.comp_apply,change_base,change_base,change_base]
  rfl

theorem change_id : change (RingHom.id B) = RingHom.id (Laurent B) := by
  apply IsFractionRing.ringHom_ext (A:=PowerSeries B)
  intro a
  rw [change_base]
  rfl

def const (B : Type) [Field B] : B →+* Laurent B :=
  (algebraMap (PowerSeries B) (Laurent B)).comp PowerSeries.C

theorem change_const (f : B →+* C) (a : B) : change f (const B a) = const C (f a) := by
  simp only [const,RingHom.comp_apply,change_base,map_C]

theorem change_t (f : B →+* C) : change f (s B) = s C := by
  change change f (algebraMap (PowerSeries B) (Laurent B) X) = _
  rw [change_base,map_X]; rfl

def changeEquiv (f : B ≃+* B) : Laurent B ≃+* Laurent B where
  __ := change f.toRingHom
  invFun := change f.symm.toRingHom
  left_inv a := by
    change ((change f.symm.toRingHom).comp (change f.toRingHom)) a = a
    rw [change_comp,show f.symm.toRingHom.comp f.toRingHom = RingHom.id B from
      RingHom.ext f.left_inv,change_id]; rfl
  right_inv a := by
    change ((change f.toRingHom).comp (change f.symm.toRingHom)) a = a
    rw [change_comp,show f.toRingHom.comp f.symm.toRingHom = RingHom.id B from
      RingHom.ext f.right_inv,change_id]; rfl

variable (B C) [Algebra B C]
def inclusion : Algebra (Laurent B) (Laurent C) := (change (algebraMap B C)).toAlgebra

attribute [local instance] inclusion

theorem parameter : algebraMap (Laurent B) (Laurent C) (s B) = s C :=
  change_t (algebraMap B C)

def lift (f : Gal(C/B)) : Gal((Laurent C)/(Laurent B)) where
  __ := changeEquiv f.toRingEquiv
  commutes' a := by
    change ((change f.toRingEquiv.toRingHom).comp (change (algebraMap B C))) a =
      change (algebraMap B C) a
    rw [change_comp,show f.toRingEquiv.toRingHom.comp (algebraMap B C) =
        algebraMap B C from RingHom.ext f.commutes]

theorem lift_frob [Fintype B] [Fintype C] (h : Fintype.card B = 64) (a : C) :
    lift B C (frobeniusAlgEquivOfAlgebraic B C) (const C a) = const C (a^64) := by
  rw [← h]
  exact change_const (frobeniusAlgEquivOfAlgebraic B C).toRingEquiv.toRingHom a

def prime (B : Type) [Field B] : Ideal (PowerSeries B) := Ideal.span {X}

theorem isPrime : (prime B).IsPrime :=
  (Ideal.span_singleton_prime (X_ne_zero (R:=B))).mpr X_prime

theorem inside : (X : PowerSeries B) ∈ prime B := Ideal.subset_span (Set.mem_singleton _)

theorem simple : (X : PowerSeries B) ∉ (prime B)^2 := by
  rw [prime,Ideal.span_singleton_pow,Ideal.mem_span_singleton,pow_two]
  rintro ⟨z,hz⟩
  apply (X_prime (R:=B)).not_dvd_one
  refine ⟨z,mul_left_cancel₀ X_ne_zero ?_⟩
  rw [mul_one,← mul_assoc,← hz]

end
end UnitDistance.BinaryTower.Slope.Coordinates.Place
