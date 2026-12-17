module

public import UnitDistance.Ihara.High.Cut

@[expose] public section

/-!
# Binary periods for breaks 37/15 and 8/3

Every numerator lies in one of three positions above the integer part
of the lower endpoint. Shifting by a full period preserves the position
and the test for inclusion. From index four on, both quotients are two,
and the remaining bits are obtained by adjoining one fixed block.
-/

namespace UnitDistance.Ihara.High.Profile
open UnitDistance.BinaryTower (ones ones_block)
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {C : Cut} {j m d L : ℕ}

/-- The untruncated label condition. -/
def entry (C : Cut) (j m : ℕ) : Prop :=
  (j = 0 ∧ m = 4) ∨
    (0 < j ∧ m%2 = 1 ∧ C.a*2^j < C.b*m ∧ C.b*m ≤ C.a*(2^j+1))

instance (C : Cut) (j m : ℕ) : Decidable (entry C j m) := by
  unfold entry
  infer_instance

theorem entry_of_label (h : label C L j m) : entry C j m := by
  rcases h with h | ⟨hj,ho,ha,hb,_⟩
  · exact .inl h
  exact .inr ⟨hj,ho,ha,hb⟩

def candidate (C : Cut) (j d : ℕ) : ℕ := C.a * 2^j / C.b + d + 1

theorem candidate_exists (h : entry C j m) : ∃ d < 3, m = candidate C j d := by
  have ha := C.hi
  have hl := C.lo
  have hb := C.den
  have he : C.a * 2^j < C.b * m ∧ C.b * m ≤ C.a * 2^j + C.a := by
    rcases h with ⟨rfl,rfl⟩ | ⟨_,_,ha',hb'⟩
    · rw [pow_zero, mul_one]
      omega
    rw [Nat.mul_succ] at hb'
    exact ⟨ha',hb'⟩
  have h₁ : C.a * 2^j / C.b < m := by
    rw [Nat.div_lt_iff_lt_mul hb, mul_comm m]
    exact he.1
  have h₂ : m ≤ C.a * 2^j / C.b + 3 := by
    by_contra! h'
    have ht := Nat.mul_le_mul_left C.b (show C.a * 2^j / C.b + 4 ≤ m by omega)
    rw [Nat.mul_add] at ht
    have := Nat.mod_add_div (C.a * 2^j) C.b
    have := Nat.mod_lt (C.a * 2^j) hb
    omega
  refine ⟨m - C.a * 2^j / C.b - 1, ?_, ?_⟩
  · omega
  unfold candidate
  omega

def period (C : Cut) : ℕ := if C.a = 37 then 4 else 2
def gain (C : Cut) : ℕ := if C.a = 37 then 3 else 1
def jump (C : Cut) : ℕ := if C.a = 37 then 37 else 8
def block (C : Cut) : ℕ := if C.a = 37 then 7 else 2

theorem period_pos (C : Cut) : 0 < period C := by unfold period; split <;> decide
theorem gain_pos (C : Cut) : 0 < gain C := by unfold gain; split <;> decide

theorem scaled (hc : C = cutA ∨ C = cutB) (j : ℕ) :
    C.a * 2^(j + period C) = C.a * 2^j + C.b * (2^j * jump C) := by
  have he : C.a * 2^period C = C.a + C.b * jump C := by
    rcases hc with rfl | rfl <;> decide
  rw [pow_add, mul_left_comm C.a (2^j), he]
  ring

theorem candidate_shift (hc : C = cutA ∨ C = cutB) (j d : ℕ) :
    candidate C (j + period C) d = candidate C j d + 2^j * jump C := by
  unfold candidate
  rw [scaled hc, Nat.add_mul_div_left _ _ C.den]
  omega

theorem entry_shift (hc : C = cutA ∨ C = cutB) (hj : 4 ≤ j) (m : ℕ) :
    entry C (j + period C) (m + 2^j * jump C) ↔ entry C j m := by
  have he : 2^j % 2 = 0 := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [hn, pow_succ]
    omega
  have ho : (m + 2^j * jump C) % 2 = m % 2 := by
    simp [Nat.add_mod, Nat.mul_mod, he]
  unfold entry
  rw [ho, Nat.mul_succ, Nat.mul_succ, scaled hc, Nat.mul_add C.b]
  omega

theorem entry_bounds (hc : C = cutA ∨ C = cutB) (hj : 4 ≤ j) (h : entry C j m) :
    2 * 2^j ≤ m ∧ m < 3 * 2^j := by
  have h₁ : 16 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  rcases h with ⟨h,_⟩ | ⟨_,_,ha,hb⟩
  · omega
  rcases hc with rfl|rfl <;> simp only [cutA,cutB] at ha hb <;> omega

theorem weight_two {n x : ℕ} (hx : x < 2^n) :
    weight n (x + 2^n * 2) = 2 + ones x := by
  rw [weight, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx, zero_add]

theorem weight_shift (hc : C = cutA ∨ C = cutB) (hj : 4 ≤ j) (h : entry C j m) :
    weight (j + period C) (m + 2^j * jump C) = weight j m + gain C := by
  obtain ⟨hl,hu⟩ := entry_bounds hc hj h
  let x := m - 2 * 2^j
  have hx : x < 2^j := by unfold x; omega
  have hm : m = x + 2^j * 2 := by unfold x; omega
  have hb : x + 2^j * block C < 2^(j + period C) := by
    rw [pow_add]
    rcases hc with rfl|rfl <;> norm_num [period,block,cutA,cutB] <;> omega
  have he : m + 2^j * jump C = (x + 2^j * block C) + 2^(j + period C) * 2 := by
    rw [pow_add]
    rcases hc with rfl|rfl <;> norm_num [period,block,jump,cutA,cutB] <;> omega
  have hw : weight j m = 2 + ones x := by rw [hm]; exact weight_two hx
  have hd : ones (block C) = gain C := by rcases hc with rfl|rfl <;> decide +kernel
  rw [he, weight_two hb, ones_block j x _ hx, hd, hw, add_assoc]

theorem growth (hc : C = cutA ∨ C = cutB) {n : ℕ}
    (h : entry C j (candidate C j d)) (hj : 4 + n * period C ≤ j) :
    n * gain C ≤ weight j (candidate C j d) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul] at hj
    obtain ⟨i,rfl⟩ : ∃ i, j = i + period C := ⟨j - period C, by omega⟩
    have hi : 4 ≤ i := by omega
    rw [candidate_shift hc, entry_shift hc hi] at h
    rw [candidate_shift hc, weight_shift hc hi h, Nat.succ_mul]
    exact Nat.add_le_add_right (ih h (by omega)) _

/-- Exclusive upper bound on the first component of every retained label. -/
def limit (C : Cut) (L : ℕ) : ℕ := 4 + (L / gain C + 1) * period C

theorem label_bound (hc : C = cutA ∨ C = cutB) (h : label C L j m) : j < limit C L := by
  obtain ⟨d,_,rfl⟩ := candidate_exists (entry_of_label h)
  by_contra! hn
  have hh := growth hc (n := L / gain C + 1) (entry_of_label h) hn
  have ht : L < (L / gain C + 1) * gain C :=
    (Nat.div_lt_iff_lt_mul (gain_pos C)).mp (Nat.lt_succ_self _)
  unfold limit at hn
  rcases h with ⟨h,_⟩ | ⟨_,_,_,_,h⟩ <;> omega

end UnitDistance.Ihara.High.Profile
