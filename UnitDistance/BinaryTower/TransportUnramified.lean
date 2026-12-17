module

public import UnitDistance.BinaryTower.TransportTrace
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-! Choose a single unramified lift of the inverse Frobenius digit.
Its successive squares supply every coefficient of the normalized
equation, including when the original digit vanishes. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section


open IsLocalRing

section
variable {A C B : Type} [CommRing A] [CommRing C] [Field B]
    (ρ : A →+* B) (hs : Function.Surjective ρ) (hk : ∀ x, ρ x = 0 → (2:A) ∣ x)
    (ι : A →+* C) {π : C} {n : ℕ} (hf : ∀ x : B, x^(2^n) = x)

include hs hk hf

theorem choose_lift (a : A) {k : ℕ} (hn : k ≤ n) :
    ∃ w e : A, ρ w = ρ a ^ (2^(n-k)) ∧ w^(2^k) - a = 2*e := by
  obtain ⟨w,hw⟩ := hs (ρ a ^ (2^(n-k)))
  have h : ρ (w^(2^k) - a) = 0 := by
    rw [map_sub,map_pow,hw,← pow_mul,← pow_add,Nat.sub_add_cancel hn,hf,sub_self]
  obtain ⟨e,he⟩ := hk _ h
  exact ⟨w,e,hw,he⟩

theorem unramified_four (a : A) (hn : 2 ≤ n) (hp : π^4 = 2) :
    ∃ (w : A) (u c : C), ρ w = ρ a ^ (2^(n-2)) ∧
      Expansion π (π^3) (ι a) (ι w) u c := by
  obtain ⟨w,e,hw,he⟩ := choose_lift ρ hs hk hf a hn
  refine ⟨w,_,_,hw,four (a:=(ι w)^2) (e:=ι e) (f:=(ι w)^2) hp ?_ ?_⟩
  · rw [← pow_mul,← map_pow,← map_sub]
    exact (congrArg ι he).trans (by rw [map_mul,map_ofNat])
  · ring

theorem unramified_eight (a : A) (hn : 3 ≤ n) (hp : π^8 = 2) :
    ∃ (w : A) (u c : C), ρ w = ρ a ^ (2^(n-3)) ∧
      Expansion π (π^7) (ι a) (ι w) u c := by
  obtain ⟨w,e,hw,he⟩ := choose_lift ρ hs hk hf a hn
  refine ⟨w,_,_,hw,eight (a:=(ι w)^4) (b:=(ι w)^2) (e:=ι e)
    (f:=(ι w)^4) (g:=(ι w)^2) hp ?_ ?_ ?_⟩
  · rw [← pow_mul,← map_pow,← map_sub]
    exact (congrArg ι he).trans (by rw [map_mul,map_ofNat])
  · ring
  · ring

end

section
variable {A B : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field B] (e : B ≃+* ResidueField A)

theorem of_digit {π a b : A} (hp : Irreducible π)
    (h : residue A a = residue A b) : π ∣ a-b := by
  rw [← Ideal.mem_span_singleton,← hp.maximalIdeal_eq,← residue_eq_zero_iff,map_sub,h,sub_self]

def readDigit : A →+* B := e.symm.toRingHom.comp (residue A)

theorem read_surj : Function.Surjective (readDigit e) := by
  intro x
  obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective (e x : ResidueField A)
  exact ⟨u,show e.symm (residue A u) = x by
    rw [show residue A u = e x from hu,e.symm_apply_apply]⟩

theorem read_kernel (hp : Irreducible (2:A)) (x : A) :
    readDigit e x = 0 ↔ (2:A) ∣ x := by
  change e.symm (residue A x) = 0 ↔ _
  rw [map_eq_zero_iff _ e.symm.injective,residue_eq_zero_iff,hp.maximalIdeal_eq,
    Ideal.mem_span_singleton]

end

theorem common_exponent :
    86955 = (2*170+1)*255 ∧ 86955 = (2*42+1)*1023 := by decide

theorem odd_power_digit {A : Type} [CommRing A] {x a : A} {k : ℕ}
    (h : x^k = 1 + 2*a) (m : ℕ) :
    ∃ c : A, x^((2*m+1)*k) = 1 + 2*(a+2*c) := by
  rw [Nat.mul_comm,pow_mul,h]
  exact digit_power a m

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
