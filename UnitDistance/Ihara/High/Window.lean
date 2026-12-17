module

public import UnitDistance.Ihara.High.Grid

@[expose] public section

/-!
# Vanishing on a sufficiently divisible set of weights

Work directly with the one-sided series whose Taylor expansion is needed.
In each nonlinear product the binary carry lemma controls how far the two
weights can leave the divisibility range. Thus exact relations are needed
only on that range. No passage to a two-sided formal dyadic series is used.
-/
namespace UnitDistance.Ihara.High
open UnitDistance.BinaryTower.Slope (bit value substitute substitute_self carry)
open UnitDistance.BinaryTower (ones)
open PowerSeries
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable {R : Type*} [Ring R] [CharP R 2] {C : Cut} {P : (PowerSeries R)ˣ}
    {W : ℕ → AddSubgroup R} {K L : ℕ}

structure Window (C : Cut) (P : (PowerSeries R)ˣ) (W : ℕ → AddSubgroup R) (K L : ℕ) : Prop where
  nil : W (L+1) = ⊥
  anti : Antitone W
  mul : ∀ {i j x y}, x ∈ W i → y ∈ W j → x*y ∈ W (i+j)
  aug : ∀ a b, 0 < a → value P a b ∈ W 1
  digits : ∀ a b, value P a b ∈ W (ones b)
  finite : ∀ i b, L*2^i < b → value P (2^i) b = 0
  eqs : ∀ b, 2^K ∣ b → Equations C (fun a => value P a b) b

theorem Equations.map {A B : Type*} [AddCommGroup A] [AddCommGroup B] {b : ℕ} {q : ℕ → A}
    (h : Equations C q b) (f : A →+ B) : Equations C (fun i => f (q i)) b where
  odd := fun k m hb hu hm => by rw [h.odd k m hb hu hm,map_zero]
  fourth := fun i hb => by rw [h.fourth i hb,map_zero]
  sparse := fun k j m hb hj hm h₁ h₂ => by rw [h.sparse k j m hb hj hm h₁ h₂,map_zero]

theorem moves_of_products {b d : ℕ} (T : AddSubgroup R)
    (h : ∀ a c, 0 < a → 0 < c → C.a*(a+c)+d < C.b*b →
      ∀ i < c, ∀ y z, y+z=b → value P a y * value P (c-i) z ∈ T) :
    Moves C (fun a => QuotientAddGroup.mk' T (value P a b)) b d := by
  constructor
  · intro i hs hn
    have hi : 0 < 2^i := by positivity
    have he := substitute_self P hi T (h _ _ hi hi hs)
    rw [if_neg hn,sub_zero] at he
    exact (QuotientAddGroup.eq_zero_iff _).mpr he
  · intro a c ha hc hca hs
    have he := (QuotientAddGroup.eq_zero_iff _).mpr (substitute P ha T (h _ _ ha hc hs) hca)
    change QuotientAddGroup.mk' T (_ - _) = 0 at he
    rw [map_sub,sub_eq_zero] at he
    simpa only [apply_ite (QuotientAddGroup.mk' T),map_zero] using he

theorem Window.gain (h : Window C P W K L) {n a c i y z d : ℕ}
    (ha : 0 < a) (hi : i < c)
    (hs : C.a*(a+c)+2*d < C.b*(y+z))
    (hy : C.a*a+d < C.b*y → value P a y ∈ W n)
    (hz : C.a*(c-i)+d < C.b*z → value P (c-i) z ∈ W n) :
    value P a y * value P (c-i) z ∈ W (n+1) := by
  by_cases ht : C.a*a+d < C.b*y
  · exact h.mul (hy ht) (h.aug _ _ (by omega))
  rw [Nat.add_comm n]
  apply h.mul (h.aug _ _ ha) (hz ?_)
  rw [Nat.mul_add,Nat.mul_add] at hs
  have := Nat.mul_le_mul_left C.a (Nat.sub_le c i)
  omega

theorem Window.high (h : Window C P W K L) (n : ℕ) :
    ∀ a b, 0 < a → 2^(K+n*L) ∣ b → C.a*a < C.b*b → value P a b ∈ W (n+1) := by
  induction n with
  | zero => exact fun a b ha _ _ => h.aug _ _ ha
  | succ n ih =>
    intro a b ha hd hs
    have hk : 2^K ∣ b := dvd_trans (pow_dvd_pow 2 (Nat.le_add_right K _)) hd
    refine (QuotientAddGroup.eq_zero_iff _).mp
      (exact_slice (moves_of_products (W (n+1+1)) ?_)
        ((h.eqs b hk).map (QuotientAddGroup.mk' _)) ha hs)
    intro u c hu hc ht i hi y z he
    by_cases ht' : ones y + ones z ≤ L
    · rw [Nat.succ_mul,← Nat.add_assoc,← he] at hd
      obtain ⟨hy,hz⟩ := carry hd ht'
      exact h.gain (d:=0) hu hi (by rw [he]; exact ht)
        (ih _ _ hu hy) (ih _ _ (by omega) hz)
    · have hx := h.anti (show L+1 ≤ ones y + ones z by omega)
        (h.mul (h.digits u y) (h.digits (c-i) z))
      rw [h.nil,AddSubgroup.mem_bot] at hx
      rw [hx]
      exact AddSubgroup.zero_mem _

end
end UnitDistance.Ihara.High
