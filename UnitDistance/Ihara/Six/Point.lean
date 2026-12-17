module

public import UnitDistance.Ihara.Six.Interface
public import UnitDistance.Ihara.RationalReduction
public import Mathlib.FieldTheory.RatFunc.IntermediateField

@[expose] public section

/-!
# Ordinary closed places on the binary rational line

At a finite place x maps to α+T. The simple parameter x^(#R)+x
is useful for approximation at that place, even though it may have
other zeros. The reciprocal coordinate realizes infinity.
-/
namespace UnitDistance.Ihara.Six
open Seed Curve Series LaurentSeries Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

abbrev F₀ := RatFunc k
abbrev indet : F₀ := RatFunc.X

theorem generates (z : F₀) : z ∈ Seed.rational indet := by
  rw [Seed.rational,indet,RatFunc.adjoin_X]
  trivial

theorem trans : Transcendental k indet := RatFunc.transcendental_X

def evaluate {L : Type} [Field L] [Algebra k L] {a : L}
    (h : Transcendental k a) : F₀ →ₐ[k] L :=
  (Seed.rational a).val.comp (RatFunc.algEquivOfTranscendental a h).toAlgHom

theorem evaluate_indet {L : Type} [Field L] [Algebra k L] {a : L}
    (h : Transcendental k a) : evaluate h indet = a :=
  RatFunc.algEquivOfTranscendental_X a h

structure Point where
  R : Type
  [field : Field R]
  [char : CharP R 2]
  [base : Algebra k R]
  [finite : Finite R]
  a : R
  all : ∀ z, z ∈ Seed.rational a
  d : ℕ
  size : Nat.card R = 2^d

attribute [instance] Point.field Point.char Point.base Point.finite

namespace Point
variable (p : Point)

def poly : k[X] := minpoly k p.a
theorem integral : IsIntegral k p.a := IsIntegral.of_finite k p.a
theorem monic : p.poly.Monic := minpoly.monic p.integral
theorem irreducible : Irreducible p.poly := minpoly.irreducible p.integral
theorem root : aeval p.a p.poly = 0 := minpoly.aeval _ _
theorem degree : p.poly.natDegree = p.d := by
  have ht : Nat.card (Seed.rational p.a) = Nat.card p.R :=
    Nat.card_eq_of_bijective (Seed.rational p.a).val
      ⟨Subtype.val_injective,fun z => ⟨⟨z,p.all z⟩,rfl⟩⟩
  rw [Module.natCard_eq_pow_finrank (K:=k),p.size,Nat.card_zmod,
    IntermediateField.adjoin.finrank p.integral] at ht
  exact Nat.pow_right_injective (by decide : 1 < 2) ht

theorem positive : 0 < p.poly.natDegree := minpoly.natDegree_pos p.integral

def value := evaluate (shifted_transc p.a)

def slot : Slot F₀ where
  R := p.R
  loc := p.value.toRingHom

theorem at_x : p.value indet = inc p.R (shifted p.a) := evaluate_indet _

theorem reduces : Red (p.value indet) p.a := ⟨_,p.at_x.symm,shifted_at _⟩

theorem uniform :
    val p.R (p.value (indet^(2^p.d : ℕ) + indet)) = val p.R (param p.R) := by
  rw [map_add p.value,map_pow p.value,p.at_x]
  exact Residue.shifted_value p.d p.size _

theorem approx (y : p.R⸨X⸩) :
    ∃ z, val p.R (y - p.value z) ≤ 1 := by
  have h : Approx (fun _ : Unit => p.value.toRingHom) (indet^(2^p.d : ℕ)+indet) := by
    refine ⟨fun _ => p.uniform,?_⟩
    intro r
    obtain ⟨z,hz⟩ := Residue.red_fraction p.value p.reduces ⟨r (),p.all _⟩
    exact ⟨z,fun _ => hz⟩
  obtain ⟨z,hz⟩ := h.dense (fun _ => y)
  exact ⟨z,hz ()⟩

abbrev infinity : Slot F₀ where
  R := k
  loc := (evaluate (infinity_transc k)).toRingHom

theorem infinity_x : infinity.loc indet = (param k)⁻¹ := evaluate_indet _

theorem infinity_large : 1 < val k (infinity.loc indet) := by
  rw [infinity_x,map_inv₀]
  exact (one_lt_inv₀ ((val k).pos_iff.mpr (param_ne k))).mpr (param_small k)

theorem infinity_approx (y : k⸨X⸩) :
    ∃ z, val k (y - infinity.loc z) ≤ 1 := by
  have h : Approx (fun _ : Unit => infinity.loc) indet⁻¹ := by
    refine ⟨fun _ => ?_,?_⟩
    · rw [map_inv₀ infinity.loc,infinity_x,inv_inv]
    intro r
    have hb : r () = 0 ∨ r () = 1 := (by decide +kernel : ∀ z : k, z = 0 ∨ z = 1) _
    rcases hb with h|h
    · exact ⟨0,fun _ => by rw [map_zero,h]; exact Red.zero⟩
    · exact ⟨1,fun _ => by rw [map_one,h]; exact Red.one⟩
  obtain ⟨z,hz⟩ := h.dense (fun _ => y)
  exact ⟨z,hz ()⟩

end Point
end
end UnitDistance.Ihara.Six
