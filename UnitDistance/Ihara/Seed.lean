module

public import UnitDistance.Ihara.EisensteinData
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Original and integral presentations of the binary curve

The field operations here are those of an arbitrary field of characteristic
two. In particular the identities apply to every extension of a valuation
at the cubic place. No assumption on the degree of the field is made.
-/
namespace UnitDistance.Ihara.Seed
open Code
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

section Equations
variable {K : Type} [CommRing K]

def D (x : K) : K := x^3 + x + 1
def B (x : K) : K := x^2 + x

theorem eval2 (x : K) : eval x 2 = x := by
  simpa using eval_even x 1

theorem eval4 (x : K) : eval x 4 = x^2 := by
  simpa [eval2,pow_two] using eval_even x 2

theorem eval5 (x : K) : eval x 5 = 1+x^2 := by
  simpa [Nat.bit,eval2,pow_two] using eval_bit x true 2

theorem evalD (x : K) : eval x 11 = D x := by
  have h : eval x 11 = 1 + x * eval x 5 := eval_bit x true 5
  rw [h,eval5,D]
  ring

variable [CharP K 2]

theorem evalB (x : K) : eval x 6 = B x := by
  rw [← show 4 ^^^ 2 = (6:ℕ) by decide +kernel,eval_add,eval4,eval2,B]

theorem evalDB (x : K) : eval x 58 = D x * B x := by
  rw [← show carry 11 6 = 58 by decide +kernel,eval_carry,evalD,evalB]

theorem eval20 (x : K) : eval x 20 = B x * B x := by
  rw [← show carry 6 6 = 20 by decide +kernel,eval_carry,evalB]

theorem eval12 (x : K) : eval x 12 = B x * x := by
  rw [← show carry 6 2 = 12 by decide +kernel,eval_carry,evalB,eval2]

theorem eval24 (x : K) : eval x 24 = B x * x^2 := by
  rw [← show carry 6 4 = 24 by decide +kernel,eval_carry,evalB,eval4]

/-- An Artin–Schreier equation with the denominator cleared. -/
def AS (x z h : K) : Prop := D x ^ 3 * (z^2 + z) = B x * h

end Equations

variable {K : Type} [Field K] [CharP K 2]

structure Roots (x : K) where
  w : K
  ze : K
  z0 : K
  z1 : K
  z2 : K
  hd : D x ≠ 0
  hw : w^2 = D x * B x + D x * w
  he : AS x ze (B x + w)
  h0 : AS x z0 1
  h1 : AS x z1 x
  h2 : AS x z2 (x^2)

theorem quad_exists [IsAlgClosed K] (l c : K) : ∃ y : K, y^2 = c + l*y := by
  let p : Polynomial K := Polynomial.C (1:K) * Polynomial.X^2 +
    Polynomial.C (-l) * Polynomial.X + Polynomial.C (-c)
  have hp : p.degree ≠ 0 := by
    have h : p.natDegree = 2 := Polynomial.natDegree_quadratic one_ne_zero
    intro he
    have hh : p.natDegree = 0 := by simp [Polynomial.natDegree,he]
    omega
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p hp
  refine ⟨y,?_⟩
  simp only [Polynomial.IsRoot,p,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C,one_mul] at hy
  linear_combination hy

theorem as_exists [IsAlgClosed K] (x : K) (hd : D x ≠ 0) (h : K) :
    ∃ z : K, AS x z h := by
  obtain ⟨z,hz⟩ := quad_exists (1:K) (B x * h / D x^3)
  refine ⟨z,?_⟩
  unfold AS
  rw [hz,one_mul,add_assoc,twice,add_zero,mul_div_cancel₀ _ (pow_ne_zero 3 hd)]

theorem roots_exist [IsAlgClosed K] (x : K) (hd : D x ≠ 0) : Nonempty (Roots x) := by
  obtain ⟨w,hw⟩ := quad_exists (D x) (D x * B x)
  obtain ⟨ze,he⟩ := as_exists x hd (B x+w)
  obtain ⟨z0,h0⟩ := as_exists x hd 1
  obtain ⟨z1,h1⟩ := as_exists x hd x
  obtain ⟨z2,h2⟩ := as_exists x hd (x^2)
  exact ⟨⟨w,ze,z0,z1,z2,hd,hw,he,h0,h1,h2⟩⟩

def translate (d l z n : K) : K := l*z + n/d^2

theorem translate_spec (d l z n : K) (h : d ≠ 0) :
    d^2 * translate d l z n = d^2 * l * z + n := by
  rw [translate,mul_add,mul_div_cancel₀ _ (pow_ne_zero 2 h),mul_assoc]

namespace Roots
variable {x : K} (a : Roots x)

def e1 : C1 → K := pair (eval x) a.w
def u : K := translate (D x) (D x) a.ze (a.e1 n1)
def e2 : C2 → K := pair a.e1 a.u
def v : K := translate (D x) (D x) a.z0 (a.e2 n2)
def e3 : C3 → K := pair a.e2 a.v
def r : K := translate (D x) a.w a.z1 (a.e3 n3)
def e4 : C4 → K := pair a.e3 a.r
def s : K := translate (D x) a.u a.z2 (a.e4 n4)

theorem sound1 : Sound o1 a.e1 := by
  apply (base_sound x).quad l0 c0
  simpa only [c0,l0,evalDB,evalD] using a.hw

theorem ef1 : a.e1 f1 = B x * (B x + a.w) := by
  simp only [e1,pair,f1,eval20,evalB,mul_add]

theorem hu : a.u^2 = a.e1 c1 + D x * a.u := by
  have hd : a.e1 d1 = D x := by simp [e1,d1,pair,evalD]
  have hl : a.e1 l1 = D x := hd
  rw [← hl]
  apply change_of_variable (z:=a.ze) a.sound1 check1
  · rw [hd]
    exact a.hd
  · rw [hd,a.ef1]
    exact a.he
  · simp only [hd,hl]
    exact translate_spec _ _ _ _ a.hd

theorem sound2 : Sound o2 a.e2 := by
  apply a.sound1.quad l1 c1
  have hl : a.e1 l1 = D x := by simp [e1,l1,pair,evalD]
  rw [hl]
  exact a.hu

theorem hv : a.v^2 = a.e2 c2 + D x * a.v := by
  have hd : a.e2 d2 = D x := by simp [e2,e1,d2,pair,evalD]
  have hl : a.e2 l2 = D x := hd
  have hf : a.e2 f2 = B x * 1 := by simp [e2,e1,f2,pair,evalB]
  rw [← hl]
  apply change_of_variable (z:=a.z0) a.sound2 check2
  · rw [hd]
    exact a.hd
  · rw [hd,hf]
    exact a.h0
  · simp only [hd,hl]
    exact translate_spec _ _ _ _ a.hd

theorem sound3 : Sound o3 a.e3 := by
  apply a.sound2.quad l2 c2
  have hl : a.e2 l2 = D x := by simp [e2,e1,l2,pair,evalD]
  rw [hl]
  exact a.hv

theorem hr : a.r^2 = a.e3 c3 + a.w * a.r := by
  have hd : a.e3 d3 = D x := by simp [e3,e2,e1,d3,pair,evalD]
  have hl : a.e3 l3 = a.w := by simp [e3,e2,e1,l3,pair]
  have hf : a.e3 f3 = B x * x := by simp [e3,e2,e1,f3,pair,eval12]
  rw [← hl]
  apply change_of_variable (z:=a.z1) a.sound3 check3
  · rw [hd]
    exact a.hd
  · rw [hd,hf]
    exact a.h1
  · simp only [hd,hl]
    exact translate_spec _ _ _ _ a.hd

theorem sound4 : Sound o4 a.e4 := by
  apply a.sound3.quad l3 c3
  have hl : a.e3 l3 = a.w := by simp [e3,e2,e1,l3,pair]
  rw [hl]
  exact a.hr

theorem hs : a.s^2 = a.e4 c4 + a.u * a.s := by
  have hd : a.e4 d4 = D x := by simp [e4,e3,e2,e1,d4,pair,evalD]
  have hl : a.e4 l4 = a.u := by simp [e4,e3,e2,e1,l4,pair]
  have hf : a.e4 f4 = B x * x^2 := by simp [e4,e3,e2,e1,f4,pair,eval24]
  rw [← hl]
  apply change_of_variable (z:=a.z2) a.sound4 check4
  · rw [hd]
    exact a.hd
  · rw [hd,hf]
    exact a.h2
  · simp only [hd,hl]
    exact translate_spec _ _ _ _ a.hd

end Roots
end
end UnitDistance.Ihara.Seed
