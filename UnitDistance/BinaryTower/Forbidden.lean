module

public import UnitDistance.BinaryTower.Cocycle

@[expose] public section

/-!
# Vanishing outside the allowed slope

This is the linear step at one precision. The coefficient module may
be any additive monoid, including a quotient by the next augmentation
power. The only input from Taylor substitution is the coefficient
identity on the forbidden side of the line.
-/
namespace UnitDistance.BinaryTower.Slope
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {V : Type*} [AddCommMonoid V] {C : Cut} {Q : ℕ → ℕ → V}

structure Kept (C : Cut) (Q : ℕ → ℕ → V) : Prop where
  odd : ∀ i m, 3 ≤ m → m%2=1 → Q (2^i) (2^i*m) = 0
  square : ∀ i, Q (2^i) (2^i*2) = 0
  sparse : ∀ i j m, 0 < j → m%2=1 → C.a*2^j < C.b*m →
    C.b*m ≤ C.a*(2^j+1) → Q (2^i*2^j) (2^i*m) = 0

def Linear (C : Cut) (Q : ℕ → ℕ → V) : Prop :=
  ∀ a c b, 0 < a → 0 < c → C.a*(a+c) < C.b*b →
    lhs (fun i => Q i b) a c = if bit c b then Q a b else 0

theorem integral (h : Kept C Q) (e : Linear C Q) (i m : ℕ)
    (hm : C.a*2^i < C.b*(2^i*m)) : Q (2^i) (2^i*m) = 0 := by
  have hp : 0 < 2^i := by positivity
  have hb := C.lo
  rw [Nat.mul_left_comm C.b, Nat.mul_comm C.a] at hm
  have ha := Nat.lt_of_mul_lt_mul_left hm
  have ho : 1 < m := by
    by_contra! hl
    have := Nat.mul_le_mul_left C.b hl
    omega
  by_cases ht : m = 2
  · subst m
    exact h.square i
  rcases Nat.mod_two_eq_zero_or_one m with he|he
  · have h4 := Nat.mul_le_mul_left C.b (show 4 ≤ m by omega)
    have hz : C.a*2 < C.b*m := by have := C.hi; omega
    have hbad : C.a*(2^i+2^i) < C.b*(2^i*m) := by
      convert Nat.mul_lt_mul_of_pos_left hz hp using 1 <;> ring
    have hh := e _ _ _ hp hp hbad
    rw [diagonal,ite_eq_right (by rw [bit_mul]; omega)] at hh
    exact hh
  · exact h.odd i m (by omega) he

theorem smaller_bit (h : Kept C Q) (e : Linear C Q) (i j m : ℕ) (hj : 0 < j)
    (hm : m%2=1) (hbad : C.a*(2^i*2^j) < C.b*(2^i*m)) :
    Q (2^i*2^j) (2^i*m) = 0 := by
  have hp : 0 < 2^i := by positivity
  have hl : 2^i < 2^(i+j) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hx : C.a*2^j < C.b*m := by
    rw [Nat.mul_left_comm C.a,Nat.mul_left_comm C.b] at hbad
    exact Nat.lt_of_mul_lt_mul_left hbad
  by_cases hs : C.b*m ≤ C.a*(2^j+1)
  · exact h.sparse i j m hj hm hx hs
  have hz : C.a * (2^i*2^j + 2^i) < C.b * (2^i * m) := by
    convert Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hs) hp using 1 <;> ring
  have hdiag : Q (2^i) (2^i*m) = 0 := by
    apply integral h e
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) hz
  have hh := e _ _ _ (by positivity) hp hz
  rw [← pow_add,smaller _ _ _ hl,ite_eq_left ((bit_mul i m).mpr hm)] at hh
  rw [Nat.add_comm] at hz
  have hu := e _ _ _ hp (by positivity) hz
  have h2 : 2^j % 2 = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [pow_succ]; omega
  rw [multiple _ _ _ h2,hdiag,ite_self] at hu
  rw [← pow_add,Nat.add_comm (2^i) (2^(i+j))] at hu
  rw [← pow_add]
  exact hh.symm.trans hu

theorem power (h : Kept C Q) (e : Linear C Q) (i b : ℕ)
    (hb : C.a*2^i < C.b*b) : Q (2^i) b = 0 := by
  by_cases hd : 2^i ∣ b
  · obtain ⟨m,rfl⟩ := hd
    exact integral h e i m hb
  have hn : b ≠ 0 := by rintro rfl; simp at hb
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hl : k < i := by
    by_contra! hk
    exact hd (dvd_mul_of_dvd_left (pow_dvd_pow 2 hk) m)
  let j := i-k
  have hj : 0 < j := by unfold j; omega
  have hi : i = k+j := by unfold j; omega
  rw [hi] at hb ⊢
  rw [pow_add] at hb ⊢
  exact smaller_bit h e k j m hj (Nat.odd_iff.mp hm) hb

theorem forbidden (h : Kept C Q) (e : Linear C Q) {a b : ℕ}
    (ha : 0 < a) (hb : C.a*a < C.b*b) : Q a b = 0 := by
  let i := a.log2
  have hx : 2^i ≤ a := (Nat.le_log2 ha.ne').mp le_rfl
  have hy : a < 2^(i+1) :=
    Nat.lt_of_not_ge (fun h => (Nat.lt_succ_self i).not_ge ((Nat.le_log2 ha.ne').mpr h))
  have hh := power h e i b (lt_of_le_of_lt (Nat.mul_le_mul_left _ hx) hb)
  by_cases he : 2^i = a
  · exact he ▸ hh
  let c := a-2^i
  have hc : 0 < c := by unfold c; omega
  have hlt : c < 2^i := by unfold c; rw [pow_succ] at hy; omega
  have hs : 2^i + c = a := Nat.add_sub_of_le hx
  have hi := e (2^i) c b (by positivity) hc (hs.symm ▸ hb)
  rw [smaller _ _ _ hlt,hh,ite_self,hs] at hi
  exact hi

end UnitDistance.BinaryTower.Slope
