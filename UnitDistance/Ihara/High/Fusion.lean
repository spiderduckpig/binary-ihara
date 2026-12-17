module

public import UnitDistance.Ihara.High.FusionNormalize
public import UnitDistance.BinaryTower.Fusion

@[expose] public section

/-!
# Merging the two periodic alphabets

The shifted source satisfies all equations above the cut, including
the ratio four and every retained odd numerator. The alphabet itself
is the original one, so shifts and the linear term agree definitionally
with the construction for smaller breaks.
-/
namespace UnitDistance.Ihara.High.Fusion
open UnitDistance.BinaryTower.Slope (Weights value series qc_value atScale)
open UnitDistance.BinaryTower.Slope.Weights (shiftLetters)

export UnitDistance.BinaryTower.Slope.Fusion
  (shift_pc shift_source map_source transport start merge bounds shift repeat_period linear weights)

set_option autoImplicit false
noncomputable section

variable {R : Type*} [Ring R] [CharP R 2]
    {W : ℕ → AddSubgroup R} {x y : ℕ → R} {C : Cut} {L : ℕ}

variable (h : separate x y) (hx : Anchors C x L) (hy : Anchors C y L)
    (gx : Weights W x) (gy : Weights W y) (hn : W (L+1) = ⊥)

include h hx hy gx gy hn in
theorem high_source {a b : ℕ} (ha : 0 < a) (hd : 2^start L ∣ b)
    (hs : C.a*a < C.b*b) :
    value (series (source x y)) a b = 0 := by
  have hm := (normalized_high h gx gy hn hx hy (L+1) b hd).2 a ha
  rw [hn,AddSubgroup.mem_bot,sub_eq_zero] at hm
  rw [qc_value _ ha,hm]
  exact high_product h hx hy gx gy hn
    (dvd_trans (pow_dvd_pow 2 (Nat.le_add_right _ _)) hd) hs

include h hx hy gx gy hn in
theorem anchors {D : ℕ} (hd : start L ≤ D) :
    Anchors C (shiftLetters (source x y) D) L := by
  have hp (i j m : ℕ) (hm : 0 < m) (hs : C.a*2^j < C.b*m) :
      atScale (shiftLetters (shiftLetters (source x y) D) i) L j m = 0 := by
    let n := i+D+L
    have ht : shiftLetters (shiftLetters (source x y) D) i =
        shiftLetters (source x y) (n-L) := by
      funext q
      rw [show n-L=i+D by unfold n; omega]
      simp [shiftLetters,add_assoc]
    rw [ht,← (preserves gx gy).adapt hn (show L ≤ n by unfold n; omega) j hm]
    apply high_source h hx hy gx gy hn (by positivity)
    · exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show start L ≤ n by unfold n; omega)) _
    · rw [pow_add,mul_left_comm C.a,mul_left_comm C.b]
      exact Nat.mul_lt_mul_of_pos_left hs (by positivity)
  constructor
  · intro i
    apply hp i 0 4 (by decide)
    rw [pow_zero,mul_one]
    have := C.hi
    omega
  · exact fun i j m _ hm h₁ _ _ => hp i j m (by omega) h₁

include h hx hy gx gy hn in
theorem merged {N : ℕ} (hp : 0 < N) :
    Anchors C (merge L N x y) L :=
  anchors h hx hy gx gy hn (bounds hp).1

end
end UnitDistance.Ihara.High.Fusion
