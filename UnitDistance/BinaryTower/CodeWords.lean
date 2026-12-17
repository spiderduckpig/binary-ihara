module

public import UnitDistance.BinaryTower.Polynomial

@[expose] public section

/-! Decoding the five-bit symbols of the unshifted series. The sentinel
is preserved by the raw word product. -/
namespace UnitDistance.BinaryTower.Trace.Raw.Code
open Slope
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

def Good (x : ℕ) := 0 < x ∧ x < 2*32^(len x)

theorem lower {x : ℕ} (h : Good x) : 32^(len x) ≤ x := by
  rw [show (32:ℕ) = 2^5 by norm_num,← pow_mul,← Nat.le_log2 h.1.ne']
  unfold len; omega

theorem len_eq (n x : ℕ) (h : 32^n ≤ x) (h' : x < 2*32^n) : len x = n := by
  have hx : x ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 32^n) h).ne'
  rw [show (32:ℕ) = 2^5 by norm_num,← pow_mul,← Nat.le_log2 hx] at h
  rw [show (32:ℕ) = 2^5 by norm_num,← pow_mul,mul_comm,← pow_succ] at h'
  have hu : ¬ (5*n+1 ≤ x.log2) := fun hl => h'.not_ge ((Nat.le_log2 hx).mp hl)
  unfold len
  omega

theorem Good.empty {x : ℕ} (h : Good x) (he : len x = 0) : x = 1 := by
  have hh := h.2
  rw [he,pow_zero] at hh
  have := h.1
  omega

theorem Good.pop {x n : ℕ} (h : Good x) (he : len x = n+1) :
    Good (x/32) ∧ len (x/32) = n := by
  have hh := h.2
  have hl := lower h
  rw [he,pow_succ] at hh hl
  have ha : 0 < 32^n := by positivity
  have he' := len_eq n (x/32) (by omega) (by omega)
  exact ⟨⟨by omega,by rw [he']; omega⟩,he'⟩

theorem Good.join {x y : ℕ} (h : Good x) (g : Good y) :
    Good (joinWord x y) ∧ len (joinWord x y) = len x + len y := by
  have hx := h.1
  have hm : joinWord x y + 32^(len y) = x*32^(len y) + y := by
    unfold joinWord
    rw [Nat.sub_mul,one_mul]
    have he : 32^(len y) ≤ x*32^(len y) := Nat.le_mul_of_pos_left _ hx
    omega
  have ha : 32^(len x + len y) ≤ joinWord x y := by
    rw [pow_add]
    have := Nat.mul_le_mul_right (32^(len y)) (lower h)
    have := lower g
    omega
  have hb : joinWord x y < 2*32^(len x + len y) := by
    rw [pow_add,← mul_assoc]
    have := Nat.mul_le_mul_right (32^(len y)) (show x+1 ≤ 2*32^(len x) from h.2)
    rw [Nat.succ_mul] at this
    have := g.2
    omega
  have hs := len_eq _ _ ha hb
  exact ⟨⟨lt_of_lt_of_le (by positivity) ha,by rw [hs]; exact hb⟩,hs⟩

def letters (x : ℕ) := ((unpack 5 (len x) x).reverse)

theorem letters_length (x : ℕ) : (letters x).length = len x := by
  unfold letters
  rw [List.length_reverse]
  generalize len x = n
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [unpack,List.length_cons,ih]

theorem letters_join {x y : ℕ} (hx : Good x) (hy : Good y) :
    letters (joinWord x y) = letters x ++ letters y := by
  unfold letters
  rw [(hx.join hy).2]
  generalize hs : len y = n
  have ht : ∀ y, Good y → len y = n →
      unpack 5 (len x+n) (joinWord x y) = unpack 5 n y ++ unpack 5 (len x) x := by
    clear hs hy y
    induction n with
    | zero =>
      intro y hy hs
      have he : joinWord x y = x := by
        unfold joinWord
        rw [hs,pow_zero,mul_one,hy.empty hs]
        have := hx.1
        omega
      rw [he,unpack,List.nil_append,Nat.add_zero]
    | succ n ih =>
      intro y hy hs
      obtain ⟨hp,he⟩ := hy.pop hs
      have hj : joinWord x y = (x-1)*32^n*32+y := by rw [joinWord,hs,pow_succ,mul_assoc]
      have hd : joinWord x y / 32 = joinWord x (y/32) := by
        rw [hj,joinWord,he]
        omega
      have hu : joinWord x y % 32 = y%32 := by rw [hj]; omega
      rw [← add_assoc,unpack,unpack]
      simp only [show (2:ℕ)^5 = 32 by decide,hd,hu,ih _ hp he,List.cons_append]
  rw [ht _ hy hs,List.reverse_append]

theorem letter {i : ℕ} (hi : i < 32) : Good (32+i) ∧ letters (32+i) = [i] := by
  have h : len (32+i) = 1 := len_eq 1 _ (by norm_num <;> omega) (by norm_num <;> omega)
  unfold Good letters
  rw [h,unpack,unpack]
  simp
  all_goals omega

variable {R : Type*} [Ring R] {x : ℕ → R} {W : ℕ → AddSubgroup R}

def read (x : ℕ → R) (w : ℕ) : R := ((letters w).map x).prod
def evaluate (x : ℕ → R) (p : Poly) : R := (p.map (read x)).sum

theorem read_join {w v : ℕ} (hw : Good w) (hv : Good v) :
    read x (joinWord w v) = read x w * read x v := by
  rw [read,letters_join hw hv,List.map_append,List.prod_append,read,read]

theorem read_mem (g : Weights W x) (w : ℕ) : read x w ∈ W (len w) := by
  rw [read,← letters_length w]
  induction letters w with
  | nil => exact g.unit
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,Nat.add_comm _ 1]
    exact g.mul (g.letters i) ih

theorem evaluate_append (x : ℕ → R) (p q : Poly) :
    evaluate x (p ++ q) = evaluate x p + evaluate x q := by
  simp [evaluate]

theorem evaluate_letter {i : ℕ} (hi : i < 32) : evaluate x [32+i] = x i := by
  simp [evaluate,read,(letter hi).2]

end
end UnitDistance.BinaryTower.Trace.Raw.Code
