module

public import UnitDistance.BinaryTower.Stretch
public import UnitDistance.BinaryTower.LiftTaylor
public import UnitDistance.BinaryTower.RationalPlace

@[expose] public section

/-! Extend substitution t ↦ t/(1+u) from power series to the Laurent
field and then to every finite separable extension. -/
namespace UnitDistance.BinaryTower.Slope.Hasse
open PowerSeries Coordinates
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

variable {B E : Type} [Field B] [Field E]

def negative (B : Type) [Field B] : PowerSeries B := (1+X)⁻¹

theorem negative_zero : constantCoeff (negative B) = 1 := by
  simp [negative]

theorem negative_one : negative B * (1+X) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp)

theorem initial {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (z : PowerSeries R) :
    constantCoeff (PowerSeries.map i z) = i (constantCoeff z) := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply]

variable (B E) [Algebra (Laurent B) E]

def embedSeries : PowerSeries B →+* E :=
  (algebraMap (Laurent B) E).comp (algebraMap (PowerSeries B) (Laurent B))

theorem embedSeries_inj : Function.Injective (embedSeries B E) :=
  (algebraMap (Laurent B) E).injective.comp (IsFractionRing.injective (PowerSeries B) (Laurent B))

def base : PowerSeries B →+* PowerSeries E :=
  (PowerSeries.map (embedSeries B E)).comp (stretch (negative B))

theorem base_start (z : PowerSeries B) : constantCoeff (base B E z) = embedSeries B E z := by
  rw [base,RingHom.comp_apply,initial,start negative_zero]

theorem base_extend :
    ∃ q : Laurent B →+* PowerSeries E, (∀ z, constantCoeff (q z) = algebraMap (Laurent B) E z) ∧
      ∀ f : PowerSeries B, q (algebraMap (PowerSeries B) (Laurent B) f) = base B E f := by
  have hu : ∀ z : nonZeroDivisors (PowerSeries B), IsUnit (base B E z) := by
    intro z
    rw [isUnit_iff_constantCoeff,base_start,isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (embedSeries_inj B E)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp z.property)
  let q : Laurent B →+* PowerSeries E := IsLocalization.lift hu
  have hh (f : PowerSeries B) :
      q (algebraMap (PowerSeries B) (Laurent B) f) = base B E f :=
    IsLocalization.lift_eq _ _
  have he : constantCoeff.comp q = algebraMap (Laurent B) E := by
    apply IsFractionRing.ringHom_ext (A:=PowerSeries B)
    intro z
    rw [RingHom.comp_apply,hh,base_start]
    rfl
  exact ⟨q,DFunLike.congr_fun he,hh⟩

structure Expansion where
  op : E →+* PowerSeries E
  start : ∀ z, constantCoeff (op z) = z
  base : ∀ f : PowerSeries B, op (embedSeries B E f) = Hasse.base B E f

theorem expand [FiniteDimensional (Laurent B) E] [Algebra.IsSeparable (Laurent B) E] :
    Nonempty (Expansion B E) := by
  obtain ⟨q,hq,hb⟩ := base_extend B E
  obtain ⟨w,hw,hg⟩ := Hasse.extend q hq
  exact ⟨w,hw,fun f => (hg _).trans (hb f)⟩

theorem base_t : base B E X * (1+X) = PowerSeries.C (embedSeries B E X) := by
  let i := embedSeries B E
  have he : PowerSeries.map i (PowerSeries.map PowerSeries.C (negative B)) * (1+X) = 1 := by
    have hh := congrArg ((PowerSeries.map i).comp (PowerSeries.map PowerSeries.C))
      (negative_one (B:=B))
    simpa only [RingHom.comp_apply,map_mul,map_add,map_one,map_X] using hh
  rw [base,RingHom.comp_apply,parameter,map_mul,map_C,mul_assoc,he,mul_one]

variable {B E}

theorem Expansion.inverse (T : Expansion B E) {s : E}
    (h : embedSeries B E X * s = 1) : T.op s = PowerSeries.C s * (1+X) := by
  have h₀ := congrArg T.op h
  rw [map_mul,T.base,map_one] at h₀
  have he : T.op s * PowerSeries.C (embedSeries B E X) = 1+X := by
    rw [← base_t,← mul_assoc,mul_comm (T.op s),h₀,one_mul]
  calc
    _ = T.op s * (PowerSeries.C (embedSeries B E X) * PowerSeries.C s) := by
      rw [← map_mul,h,map_one,mul_one]
    _ = _ := by rw [← mul_assoc,he,mul_comm]

end
end UnitDistance.BinaryTower.Slope.Hasse
