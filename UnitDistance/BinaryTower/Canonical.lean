module

public import UnitDistance.BinaryTower.LowBit
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-!
# Construction of the normalized one-sided Taylor series

The coefficient at each power of two is prescribed. Elsewhere the
least-bit equation determines it using only smaller weights. A single
recursion constructs the coefficients of the series and of its
multiplicative Taylor expansion. We then prove that this recursion
agrees with the actual product with the inverse power series.
-/
namespace UnitDistance.BinaryTower.Slope
open PowerSeries Trace.Raw Finset
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

variable {R : Type*} [Ring R]

abbrev Pair (R : Type*) := R × (ℕ → R)

def cross (b : ℕ) (get : ∀ j, j < b → Pair R) (a : ℕ) : R :=
  ∑ i ∈ range b, if h : 0 < i ∧ i < b then
    (get i h.2).2 a * (get (b-i) (by omega)).1 else 0

def entries (x : ℕ → R) (b : ℕ) : Pair R := Nat.strongRecOn b fun b get =>
  if b = 0 then (1,fun _ => 0) else
    let w := cross b get
    let p := if b = low b then x b.log2 else w (low b)
    (p,fun a => (if bit a b then p else 0) + w a)

def pc (x : ℕ → R) (b : ℕ) := (entries x b).1
def qc (x : ℕ → R) (a b : ℕ) := (entries x b).2 a

def resto (x : ℕ → R) (a b : ℕ) :=
  ∑ i ∈ range b, qc x a i * pc x (b-i)

variable (x : ℕ → R)

theorem zero_entries : entries x 0 = (1,fun _ => 0) := by
  rw [entries,Nat.strongRecOn_eq]
  simp

theorem pc_zero : pc x 0 = 1 := by rw [pc,zero_entries]
theorem qc_zero (a : ℕ) : qc x a 0 = 0 := by rw [qc,zero_entries]

theorem cross_eq (a b : ℕ) : cross b (fun i _ => entries x i) a = resto x a b := by
  apply Finset.sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  split
  · rfl
  · rw [show i = 0 by omega,qc_zero,zero_mul]

theorem pc_pos {b : ℕ} (hb : 0 < b) :
    pc x b = if b = low b then x b.log2 else resto x (low b) b := by
  rw [← cross_eq]
  unfold pc
  rw [entries,Nat.strongRecOn_eq]
  simp only [ite_eq_right hb.ne']
  rfl

theorem qc_pos (a : ℕ) {b : ℕ} (hb : 0 < b) :
    qc x a b = (if bit a b then pc x b else 0) + resto x a b := by
  rw [pc_pos x hb,← cross_eq x a,← cross_eq x (low b)]
  unfold qc
  rw [entries,Nat.strongRecOn_eq]
  simp only [ite_eq_right hb.ne']
  rfl

def series : (PowerSeries R)ˣ :=
  let p := PowerSeries.mk (pc x)
  have hp : constantCoeff p = (↑(1:Rˣ) : R) := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_mk,pc_zero]; rfl
  ⟨p,invOfUnit p 1,mul_invOfUnit p 1 hp,invOfUnit_mul p 1 hp⟩

theorem pc_coeff (b : ℕ) : coeff b (series x).val = pc x b := coeff_mk b (pc x)

variable [CharP R 2]

theorem twice (v : R) : v+v=0 := by
  rw [← two_mul,show (2:R)=0 by simpa using CharP.cast_eq_zero R 2,zero_mul]

theorem qc_mul {a : ℕ} (ha : 0 < a) :
    PowerSeries.mk (qc x a) * (series x).val = D a (series x).val := by
  ext b
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,D_bit,pc_coeff]
  simp only [coeff_mk,pc_coeff]
  by_cases hb : b = 0
  · subst b
    simp [qc_zero,bit,ha.ne]
  rw [sum_range_succ,Nat.sub_self,pc_zero,mul_one,qc_pos x a (Nat.pos_of_ne_zero hb)]
  change resto x a b + (_ + resto x a b) = _
  rw [add_left_comm,twice,add_zero]

theorem qc_value {a : ℕ} (ha : 0 < a) (b : ℕ) : value (series x) a b = qc x a b := by
  rw [value,flow,← qc_mul x ha,mul_assoc,(series x).val_inv,mul_one,coeff_mk]

theorem normalized {b : ℕ} (hb : 0 < b) (he : b ≠ low b) :
    value (series x) (low b) b = 0 := by
  rw [qc_value x (low_pos hb.ne'),qc_pos x _ hb,ite_eq_left (low_bit hb).1,
    pc_pos x hb,ite_eq_right he,twice]

end
end UnitDistance.BinaryTower.Slope
