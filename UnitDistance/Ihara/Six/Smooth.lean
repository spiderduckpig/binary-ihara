module

public import UnitDistance.Ihara.Six.Family
public import UnitDistance.Ihara.SmoothSeries
public import Ihara.SeriesConstants

@[expose] public section

/-!
# Laurent models at all smooth places

Solve Artin–Schreier in the power series ideal. Only the residual
equation remains, giving a split pair or a quadratic constant extension.
-/
namespace UnitDistance.Ihara.Six
open Seed Series Curve LaurentSeries Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

namespace Family
variable {R : Type} [Field R] [CharP R 2] [Algebra k R] [Finite R] {c : R⸨X⸩}

omit [Algebra k R] [Finite R] in
theorem solve {a r : R} (h : Red c a) (hr : r^2+r = a) :
    ∃ z : R⸨X⸩, z^2+z = c ∧ Red z r := by
  obtain ⟨f,rfl,rfl⟩ := h
  obtain ⟨g,hg,hg'⟩ := lift_as hr
  exact ⟨inc R g,by rw [← map_pow,← map_add,hg],g,rfl,hg'⟩

def split (w : R⸨X⸩) (hw : w^2+w = c) (hb : val R w ≤ 1) : Family c where
  J := Bool
  N := R
  n := 0
  shift := 0
  incl := RingHom.id _
  z j := if j then w+1 else w
  equation := by
    rintro (_|_)
    · exact hw
    · change (w+1)^2+(w+1) = c
      rw [add_pow_char (p:=2),one_pow]
      linear_combination hw + Code.twice (1:R⸨X⸩)
  above _ := Iff.rfl
  test a b := by
    simp only [Bool.forall_bool,Bool.false_eq_true,↓reduceIte,RingHom.id_apply,
      mul_zero,add_zero,pow_zero,div_one]
    exact Local.split_integral _ hb
  onto w' := by
    refine ⟨w' false - (w' true - w' false)*w, w' true - w' false,?_⟩
    rintro (_|_) <;>
      simp only [Bool.false_eq_true,↓reduceIte,RingHom.id_apply] <;>
      ring_nf <;> simp

theorem split_place {a r : R} (hc : Red c a) (hr : r^2+r = a) :
    ∃ q : Family c, q.n = 0 ∧ Nat.card q.N = Nat.card R ∧ Nat.card q.J = 2 := by
  obtain ⟨w,hw,hb⟩ := solve hc hr
  exact ⟨split w hw hb.bound,rfl,rfl,by change Nat.card Bool = 2; simp⟩

section Inert
open HahnSeries _root_.Ihara.Laurent
variable {b : R} (u : Quad b)

abbrev constMap := coefficients u.ι

omit [CharP R 2] [Algebra k R] [Finite R] in
theorem whole_iff {A : Type} [Field A] (x : A⸨X⸩) :
    val A x ≤ 1 ↔ ∀ n : ℤ, n < 0 → x.coeff n = 0 := by
  rw [val,valuation_le_iff_coeff_lt_log_eq_zero _ one_ne_zero,WithZero.log_one,neg_zero]

omit [CharP R 2] [Algebra k R] [Finite R] in
theorem constMap_whole (x : R⸨X⸩) : val u.L (constMap u x) ≤ 1 ↔ val R x ≤ 1 := by
  rw [whole_iff,whole_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => map_eq_zero_iff _ u.ι.injective

omit [CharP R 2] [Algebra k R] [Finite R] in
theorem constMap_pair (x y : R⸨X⸩) (n : ℤ) :
    (constMap u x + constMap u y * C u.y).coeff n = u.row (x.coeff n,y.coeff n) := by
  rw [HahnSeries.coeff_add,show (C u.y : u.L⸨X⸩) = single 0 u.y from rfl,coeff_mul_single_zero]
  rfl

omit [CharP R 2] [Algebra k R] [Finite R] in
theorem constMap_test (x y : R⸨X⸩) :
    val u.L (constMap u x + constMap u y * C u.y) ≤ 1 ↔
    val R x ≤ 1 ∧ val R y ≤ 1 := by
  rw [whole_iff,whole_iff,whole_iff]
  have h0 : u.row (0,0) = 0 := by simp [Quad.row,Residue.step]
  constructor
  · intro h
    have he (n : ℤ) (hn : n < 0) : (x.coeff n,y.coeff n) = (0,0) := by
      apply u.bij.1
      exact (constMap_pair u x y n).symm.trans ((h _ hn).trans h0.symm)
    exact ⟨fun n hn => congrArg Prod.fst (he n hn),fun n hn => congrArg Prod.snd (he n hn)⟩
  · rintro ⟨hx,hy⟩ n hn
    rw [constMap_pair,hx _ hn,hy _ hn,h0]

omit [CharP R 2] [Algebra k R] [Finite R] in
theorem constMap_surj (w : u.L⸨X⸩) : ∃ x y, constMap u x + constMap u y * C u.y = w := by
  let e := Equiv.ofBijective u.row u.bij
  have h0 : e.symm 0 = (0,0) := by
    apply e.injective
    rw [e.apply_symm_apply]
    change (0:u.L) = u.ι 0 + u.ι 0 * u.y
    simp
  let x : ZeroHom u.L R := ⟨fun z => (e.symm z).1,by rw [h0]⟩
  let y : ZeroHom u.L R := ⟨fun z => (e.symm z).2,by rw [h0]⟩
  refine ⟨w.map x,w.map y,?_⟩
  ext n
  rw [constMap_pair]
  exact e.apply_symm_apply _

def inert (w : R⸨X⸩) (hw : w^2+w + C b = c) : Family c where
  J := Unit
  N := u.L
  base := ZMod.algebra _ 2
  finite := Finite.of_surjective _ u.bij.2
  n := 0
  shift := w
  incl := constMap u
  z _ := constMap u w + C u.y
  equation _ := by
    rw [← hw,add_pow_char (p:=2),add_add_add_comm,← map_pow,← map_add,← map_pow,← map_add,
      u.equation]
    have hc : constMap u (C b) = C (u.ι b) := coeff_single u.ι 0 b
    rw [map_add (constMap u) (w^2+w) (C b),hc]
  above := constMap_whole u
  test a d := by
    rw [pow_zero,div_one,← constMap_test u]
    simp only [map_add,map_mul,mul_add,← add_assoc]
    simp
  onto z := by
    obtain ⟨x,y,he⟩ := constMap_surj u (z ())
    refine ⟨x-y*w,y,?_⟩
    rintro ⟨⟩
    rw [← he,map_sub (constMap u),map_mul (constMap u),mul_add,← add_assoc,
      sub_add_cancel,sub_self,map_zero]
    exact zero_le

omit [Algebra k R] in
theorem inert_exists {b : R} (hc : Red c b) (u : Quad b) :
    ∃ q : Family c, q.n = 0 := by
  have hC : Red (C b : R⸨X⸩) b := ⟨_, PowerSeries.coe_C b,PowerSeries.constantCoeff_C b⟩
  have h := hc.sub hC
  rw [sub_self] at h
  obtain ⟨w,hw,_⟩ := solve h (show (0:R)^2+0 = 0 by simp)
  exact ⟨inert u w (eq_sub_iff_add_eq.mp hw),rfl⟩

end Inert

theorem unramified (hc : val R c ≤ 1) : ∃ q : Family c, q.n = 0 := by
  obtain ⟨b,hb⟩ := Red.of_integral hc
  by_cases h : ∃ r, r^2+r = b
  · obtain ⟨r,hr⟩ := h
    obtain ⟨q,hq,_⟩ := split_place hb hr
    exact ⟨q,hq⟩
  · obtain ⟨u⟩ := Quad.exists_of_no_root (not_exists.mp h)
    exact inert_exists hb u

end Family

end
end UnitDistance.Ihara.Six
