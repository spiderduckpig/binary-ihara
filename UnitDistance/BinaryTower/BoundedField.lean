module

public import UnitDistance.BinaryTower.BaseDepth

@[expose] public section

/-! In a finite extension the elements whose Taylor coefficients satisfy a
linear lower bound at fixed slope form a field. Inverses are handled
by algebraicity, without expanding an inverse series at that slope. -/
namespace UnitDistance.BinaryTower.Slope.Hasse
open PowerSeries Finset Coordinates Depth
set_option autoImplicit false
set_option maxHeartbeats 1160000
noncomputable section

variable {B E : Type} [Field B] [Field E] [Algebra (Laurent B) E]
    {D : Depth E} {u r : ℤ} (d : BaseDepth B D u) (T : Expansion B E) (hr : 0 ≤ r)
include d hr

theorem bounded_series (f : PowerSeries B) :
    D.Bounded r (T.op (embedSeries B E f)) := by
  refine ⟨0,fun i => (nonnegative d T f i).weaken ?_⟩
  exact sub_le_self _ (mul_nonneg hr (Nat.cast_nonneg _))

theorem bounded_inv : D.Bounded r (T.op (embedSeries B E X)⁻¹) := by
  rw [T.inverse (mul_inv_cancel₀ d.time.1)]
  have hx : D.Lower r 0 X := by
    intro i
    rw [coeff_X]
    split
    · exact D.unit.over.weaken (sub_le_self _ (mul_nonneg hr (Nat.cast_nonneg _)))
    · exact D.zero _
  exact (D.bounded_C r _).mul ⟨_,(D.lower_one r).add hx⟩

theorem bounded_base (z : Laurent B) :
    D.Bounded r (T.op (algebraMap (Laurent B) E z)) := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (PowerSeries B) z
  rw [map_div₀,div_eq_mul_inv]
  change D.Bounded r (T.op (embedSeries B E a * (embedSeries B E b)⁻¹))
  have hne := mem_nonZeroDivisors_iff_ne_zero.mp hb
  let g := Inv_divided_by_X_pow_order hne
  have hg : (embedSeries B E (divXPowOrder b))⁻¹ = embedSeries B E g := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul,show divXPowOrder b * g = 1 from Inv_divided_by_X_pow_order_rightInv hne,map_one]
  have he : embedSeries B E b = (embedSeries B E X)^b.order.toNat *
      embedSeries B E (divXPowOrder b) := by rw [← map_pow,← map_mul,X_pow_order_mul_divXPowOrder]
  rw [he,mul_inv_rev,hg,← inv_pow,map_mul,map_mul,map_pow]
  exact (bounded_series d T hr _).mul
    ((bounded_series d T hr _).mul ((bounded_inv d T hr).pow _))

def boundedAlgebra (d : BaseDepth B D u) (T : Expansion B E) (hr : 0 ≤ r) :
    Subalgebra (Laurent B) E where
  carrier := {z | D.Bounded r (T.op z)}
  algebraMap_mem' := bounded_base d T hr
  add_mem' := fun ha hb => by
    change D.Bounded r (T.op (_+_))
    rw [map_add]
    exact Bounded.add ha hb
  mul_mem' := fun ha hb => by
    change D.Bounded r (T.op (_*_))
    rw [map_mul]
    exact Bounded.mul ha hb
  zero_mem' := by
    change D.Bounded r (T.op 0)
    rw [map_zero]; exact ⟨0,D.lower_zero _ _⟩
  one_mem' := by
    change D.Bounded r (T.op 1)
    rw [map_one]; exact ⟨0,D.lower_one r⟩

def boundedField [FiniteDimensional (Laurent B) E] (d : BaseDepth B D u)
    (T : Expansion B E) (hr : 0 ≤ r) : IntermediateField (Laurent B) E :=
  Subalgebra.IsAlgebraic.toIntermediateField (S:=boundedAlgebra d T hr)
    (fun z _ => IsAlgebraic.of_finite _ z)

theorem bounded_iff [FiniteDimensional (Laurent B) E] (z : E) :
    z ∈ boundedField d T hr ↔ D.Bounded r (T.op z) := Iff.rfl

end
end UnitDistance.BinaryTower.Slope.Hasse
