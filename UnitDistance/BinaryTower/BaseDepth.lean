module

public import UnitDistance.BinaryTower.Specialize
public import UnitDistance.BinaryTower.GaussLower

@[expose] public section

/-! Depth estimates on the base field. For positive Taylor orders
the coefficients of an integral series are multiples of t. In degree
one, subtracting the Taylor series from its initial value extracts
the linear term in t modulo t². -/
namespace UnitDistance.BinaryTower.Slope.Hasse
open PowerSeries Finset Coordinates Depth
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section

variable {B E : Type} [Field B] [Field E] [Algebra (Laurent B) E]

structure BaseDepth (B : Type) [Field B] {E : Type} [Field E] [Algebra (Laurent B) E]
    (D : Depth E) (u : ℤ) : Prop where
  pos : 0 < u
  time : D.At u (embedSeries B E X)
  integral : ∀ f, D.Over 0 (embedSeries B E f)

variable {D : Depth E} {u r : ℤ} (d : BaseDepth B D u) (T : Expansion B E)

include d in
theorem nonnegative (f : PowerSeries B) (n : ℕ) :
    D.Over 0 (coeff n (T.op (embedSeries B E f))) := by
  rw [T.base,base,RingHom.comp_apply,coeff_map]
  exact d.integral _

include d in
theorem positive_order (f : PowerSeries B) (n : ℕ) (hn : 0 < n) :
    D.Over u (coeff n (T.op (embedSeries B E f))) := by
  rw [T.base,base,RingHom.comp_apply,coeff_map]
  have he : X ∣ coeff n (stretch (negative B) f) := by
    rw [X_dvd_iff,← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (coeff n (dilate (negative B) f)) = 0
    rw [entry,pow_zero,coeff_one,ite_eq_right hn.ne',zero_mul]
  obtain ⟨g,hg⟩ := he
  rw [hg,map_mul]
  simpa only [add_zero] using d.time.over.mul (d.integral g)

def diff (T : Expansion B E) (z : E) := PowerSeries.C z - T.op z

include d in
theorem difference (hr : 0 ≤ r) (f : PowerSeries B) :
    D.Lower r (u+r) (diff T (embedSeries B E f)) := by
  apply lower_pos hr
  · simp [diff,T.start]
  intro i hi
  rw [diff,map_sub,coeff_C,ite_eq_right hi.ne',zero_sub]
  exact (positive_order d T f i hi).neg

theorem time_linear : coeff 1 (T.op (embedSeries B E X)) = -embedSeries B E X := by
  have h := congrArg (coeff 1) (base_t B E)
  rw [T.base]
  simp [coeff_one_mul,base_start] at h
  exact eq_neg_of_add_eq_zero_left h

theorem constants_base (a : B) :
    T.op (embedSeries B E (PowerSeries.C a)) =
      PowerSeries.C (embedSeries B E (PowerSeries.C a)) := by
  rw [T.base,base,RingHom.comp_apply]
  change PowerSeries.map _ (dilate _ _) = _
  rw [dilate_C,map_C]

include d in
theorem time_difference (f : PowerSeries B) (n : ℕ) (hn : 0 < n)
    (hB : ∀ b : B, b^(2^n) = b) [CharP E 2] :
    let z := embedSeries B E f
    D.Over (u+1) ((z-z^(2^n)) - coeff 1 (diff T z)) := by
  let t := embedSeries B E X
  let g := PowerSeries.mk fun p => coeff (p+1) f
  let c := embedSeries B E (PowerSeries.C (constantCoeff f))
  let y := embedSeries B E g
  have hf : embedSeries B E f = t*y + c := by
    conv => lhs; rw [eq_X_mul_shift_add_const f,map_add,map_mul]
  have ht : coeff 1 (T.op t) = -t := time_linear T
  have hc : T.op c = PowerSeries.C c := constants_base T _
  have hc' : c^(2^n) = c := by unfold c; rw [← map_pow,← map_pow,hB]
  have hh : D.Over u (t*y) := by simpa only [add_zero] using d.time.over.mul (d.integral g)
  have hu : D.Over (u+1) ((t*y)^(2^n)) := by
    apply (hh.pow _).weaken
    have hp : (2 : ℤ) ≤ ↑(2^n : ℕ) := by
      exact_mod_cast (show (2:ℕ) ≤ 2^n by have hp : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) hn.ne'; omega)
    have := mul_le_mul_of_nonneg_right hp d.pos.le
    have := d.pos
    omega
  have hv : D.Over (u+1) (t * coeff 1 (T.op y)) := by
    apply (d.time.over.mul (positive_order d T g 1 (by decide))).weaken
    have := d.pos; omega
  dsimp only
  rw [hf,add_pow_char_pow (p:=2),hc',diff,map_sub,map_add T.op,map_mul T.op,
      hc,coeff_C,ite_eq_right one_ne_zero,map_add,coeff_one_mul,ht,T.start,T.start,
      coeff_C,ite_eq_right one_ne_zero]
  convert hv.sub hu using 1
  ring

end
end UnitDistance.BinaryTower.Slope.Hasse
