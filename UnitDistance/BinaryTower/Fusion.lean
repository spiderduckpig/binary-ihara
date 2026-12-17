module

public import UnitDistance.BinaryTower.FusionShift
public import UnitDistance.BinaryTower.FusionNormalize

@[expose] public section

/-! A filtered coproduct for the periodic crossed equations.
After a sufficiently deep shift, the merged series has the same
slope bound and the sum of the inputs as its linear part. -/
namespace UnitDistance.BinaryTower.Slope.Fusion
open PowerSeries Finset Trace.Raw Weights
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
variable {R : Type*} [Ring R] [CharP R 2]
    {W : ℕ → AddSubgroup R} {x y : ℕ → R} {C : Cut} {L : ℕ}

variable (h : separate x y) (hx : Anchors C x L) (hy : Anchors C y L)
    (gx : Weights W x) (gy : Weights W y) (hn : W (L+1) = ⊥)

def start (L : ℕ) := far L+(L+1)*L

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
    apply hp i 0 2 (by decide)
    rw [pow_zero,mul_one]
    have := C.hi
    omega
  · exact fun i j m _ hm h₁ _ _ => hp i j m (by omega) h₁

def merge (L N : ℕ) (x y : ℕ → R) :=
  shiftLetters (source x y) ((start L+(L+L))*N)

theorem bounds {N : ℕ} (hp : 0 < N) :
    start L ≤ (start L+(L+L))*N ∧ L+L ≤ (start L+(L+L))*N := by
  have h := Nat.mul_le_mul_left (start L+(L+L)) (by omega : 1 ≤ N)
  rw [mul_one] at h
  omega

include h hx hy gx gy hn in
theorem merged {N : ℕ} (hp : 0 < N) :
    Anchors C (merge L N x y) L :=
  anchors h hx hy gx gy hn (bounds hp).1

include gx gy hn in
theorem shift {N j : ℕ} (hp : 0 < N) (σ : R →+* R)
    (h₁ : ∀ i, x (i+j) = σ (x i)) (h₂ : ∀ i, y (i+j) = σ (y i)) (i : ℕ) :
    merge L N x y (i+j) = σ (merge L N x y i) := by
  simp only [merge,shiftLetters]
  rw [Nat.add_right_comm i j]
  exact transport gx gy hn ((bounds (L:=L) hp).2.trans (Nat.le_add_left _ _)) σ h₁ h₂

theorem repeat_period {N : ℕ} {S : Type*} (x : ℕ → S) (hx : ∀ i, x (i+N) = x i) (i m : ℕ) :
    x (i+m*N) = x i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,← add_assoc,hx,ih]

include gx gy in
theorem linear {N : ℕ} (h₁ : ∀ i, x (i+N) = x i) (h₂ : ∀ i, y (i+N) = y i) (i : ℕ) :
    merge L N x y i - (x i + y i) ∈ W 2 := by
  have he := first gx gy (i+(start L+(L+L))*N)
  rw [repeat_period x h₁,repeat_period y h₂] at he
  exact he

include gx gy in
theorem weights (N : ℕ) : Weights W (merge L N x y) :=
  (preserves gx gy).shifted _

end
end UnitDistance.BinaryTower.Slope.Fusion
