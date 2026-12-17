module

public import UnitDistance.Ihara.High.Cut
public import UnitDistance.BinaryTower.Carry

@[expose] public section

/-!
# A fixed coefficient and two possible losses

Above a fixed binary precision the sparse and fourth equations suffice
exactly. Below it the smallest bit of the weight is bounded, so the
two comparisons cost only an additive constant in the pole order.
-/
namespace UnitDistance.Ihara.High
open UnitDistance.BinaryTower.Slope (bit bit_mul clear_smaller clear_distinct)
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {V : Type*} [AddCommGroup V] {C : Cut} {q : ℕ → V} {b d : ℕ}

structure Moves (C : Cut) (q : ℕ → V) (b d : ℕ) : Prop where
  same : ∀ i, C.a*(2^i+2^i)+d < C.b*b → ¬ bit (2^i) b → q (2^i) = 0
  join : ∀ a c, 0 < a → 0 < c → c &&& a = 0 → C.a*(a+c)+d < C.b*b →
    q (a+c) = if bit c b then q a else 0

theorem Moves.vanish (h : Moves C q b d) {D : ℕ} (hd : d ≤ D)
    (p : ∀ i, C.a*2^i+D < C.b*b → q (2^i) = 0)
    {a : ℕ} (ha : 0 < a) (hs : C.a*a+D < C.b*b) : q a = 0 := by
  let i := a.log2
  have hx : 2^i ≤ a := (Nat.le_log2 ha.ne').mp le_rfl
  have hy : a < 2^(i+1) :=
    Nat.lt_of_not_ge (fun hu => (Nat.lt_succ_self i).not_ge ((Nat.le_log2 ha.ne').mpr hu))
  have hh := p i (by have := Nat.mul_le_mul_left C.a hx; omega)
  by_cases he : 2^i = a
  · exact he ▸ hh
  let c := a-2^i
  have hc : 0 < c := by unfold c; omega
  have hlt : c < 2^i := by unfold c; rw [pow_succ] at hy; omega
  have hx' : 2^i + c = a := Nat.add_sub_of_le hx
  have hi := h.join (2^i) c (by positivity) hc (clear_smaller hlt) (by rw [hx']; omega)
  rw [hh,ite_self,hx'] at hi
  exact hi

theorem Moves.via_low {i k m : ℕ} (h : Moves C q (2^k*m) d) (hm : m%2=1)
    (hi : k < i) (h0 : q (2^k) = 0)
    (hs : C.a*(2^i+2^k)+d < C.b*(2^k*m)) : q (2^i) = 0 := by
  have hx := h.join (2^i) (2^k) (by positivity) (by positivity)
    (clear_distinct hi.ne) hs
  have hy := h.join (2^k) (2^i) (by positivity) (by positivity)
    (clear_distinct hi.ne') (by rw [Nat.add_comm (2^k)]; exact hs)
  rw [ite_eq_left ((bit_mul k m).mpr hm)] at hx
  rw [h0,ite_self,Nat.add_comm (2^k) (2^i)] at hy
  exact hx.symm.trans hy

structure Equations (C : Cut) (q : ℕ → V) (b : ℕ) : Prop where
  odd : ∀ k m, b = 2^k*m → 3 ≤ m → m%2=1 → q (2^k) = 0
  fourth : ∀ i, b = 2^i*4 → q (2^i) = 0
  sparse : ∀ k j m, b = 2^k*m → 0 < j → m%2=1 → C.a*2^j < C.b*m →
    C.b*m ≤ C.a*(2^j+1) → q (2^(k+j)) = 0

theorem exact_slice (h : Moves C q b 0) (g : Equations C q b)
    {a : ℕ} (ha : 0 < a) (hs : C.a*a < C.b*b) : q a = 0 := by
  apply h.vanish (D:=0) le_rfl _ ha hs
  intro i hi
  by_cases hd : 2^i ∣ b
  · obtain ⟨m,hb⟩ := hd
    rw [hb,Nat.add_zero,Nat.mul_left_comm C.b,Nat.mul_comm C.a] at hi
    have ho : 2 < m := by
      have := Nat.lt_of_mul_lt_mul_left hi
      by_contra! hm
      have := Nat.mul_le_mul_left C.b hm
      have := C.lo
      omega
    by_cases ht : m=4
    · exact g.fourth i (ht ▸ hb)
    rcases Nat.mod_two_eq_zero_or_one m with he|he
    · have h6 := Nat.mul_le_mul_left C.b (show 6 ≤ m by omega)
      have hz : C.a*2 < C.b*m := by have := C.hi; omega
      apply h.same i
      · rw [hb]
        convert Nat.mul_lt_mul_of_pos_left hz (by positivity : 0 < 2^i) using 1 <;> ring
      · rw [hb,bit_mul]; omega
    · exact g.odd i m hb (by omega) he
  have hn : b ≠ 0 := by rintro rfl; simp at hs
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hl : k < i := by
    by_contra! hk
    exact hd (dvd_mul_of_dvd_left (pow_dvd_pow 2 hk) m)
  have ht := Nat.odd_iff.mp hm
  let j := i-k
  have hj : 0 < j := by unfold j; omega
  have hu : i = k+j := by unfold j; omega
  have hx : C.a*2^j < C.b*m := by
    rw [hu,pow_add,Nat.mul_left_comm C.a,Nat.mul_left_comm C.b,Nat.add_zero] at hi
    exact Nat.lt_of_mul_lt_mul_left hi
  by_cases he : C.b*m ≤ C.a*(2^j+1)
  · rw [hu]
    exact g.sparse k j m rfl hj ht hx he
  have h0 : q (2^k) = 0 := by
    apply g.odd k m rfl _ ht
    by_contra! ht'
    have := Nat.mul_le_mul_left C.b (show m ≤ 1 by omega)
    have := Nat.le_mul_of_pos_right C.a (by positivity : 0 < 2^j)
    have := C.lo
    omega
  apply h.via_low ht hl h0
  rw [hu,pow_add]
  convert Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge he) (by positivity : 0 < 2^k) using 1 <;> ring

theorem low_slice_zero {k m N a : ℕ} (h : Moves C q (2^k*m) d)
    (hm : m%2=1) (hk : 2^k < N) (h0 : q (2^k) = 0)
    (ha : 0 < a) (hs : C.a*a+(d+(C.a+C.b)*N) < C.b*(2^k*m)) : q a = 0 := by
  have h₁ := Nat.mul_le_mul_left C.a hk.le
  have h₂ := Nat.mul_le_mul_left C.b hk.le
  have hr : (C.a+C.b)*N = C.a*N+C.b*N := Nat.add_mul _ _ _
  apply h.vanish (Nat.le_add_right _ _) _ ha hs
  intro i hi
  rcases lt_trichotomy i k with hi'|rfl|hi'
  · apply h.same i
    · have ht := Nat.mul_le_mul_left C.a (Nat.pow_le_pow_right (by decide : 0 < 2) hi'.le)
      rw [Nat.mul_add]
      omega
    · obtain ⟨t,ht⟩ := dvd_mul_of_dvd_left (pow_dvd_pow 2 (show i+1 ≤ k from hi')) m
      rw [show 2^k*m = 2^i*(2*t) by rw [ht,pow_succ,mul_assoc],bit_mul]; omega
  · exact h0
  · apply h.via_low hm hi' h0
    rw [Nat.mul_add]
    omega

end UnitDistance.Ihara.High
