module

public import UnitDistance.BinaryTower.OrderSupport

@[expose] public section

/-!
# Precision lost in removing the lowest possible letter

A word of weight 2b using the letter of weight one must use at
least two copies of it. What remains has binary weight at least
popcount(b-1). This gives a useful precision function even for
weights which have both low and high set bits.
-/
namespace UnitDistance.BinaryTower.Slope
open Trace.Raw Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

def extra (b : ℕ) := ones (b-1)+2

theorem doubling_ones (i : ℕ) : ones (2*i) = ones i := by
  rw [ones_step]; simp

theorem bit_double (a b : ℕ) : bit (2*a) (2*b) ↔ bit a b := by
  rw [show 2*a = Nat.bit false a by simp [Nat.bit],show 2*b = Nat.bit false b by simp [Nat.bit]]
  unfold bit
  rw [Nat.land_bit]
  simp [Nat.bit]

theorem extra_add {i j : ℕ} (hi : 0 < i) : extra (i+j) ≤ extra i + ones j := by
  rw [extra,extra,show i+j-1=i-1+j by omega]
  have := ones_add (i-1) j
  omega

theorem extra_odd {i j b : ℕ} (he : i+j=2*b) (hi : i%2=1) :
    extra b ≤ ones i + ones j := by
  rw [extra,show b-1=i/2+j/2 by omega,ones_step i,ones_step j]
  have := ones_add (i/2) (j/2)
  omega

theorem extra_high {b k : ℕ} (hb : 0 < b) (hk : 2^k ∣ b) : k+2 ≤ extra b := by
  have hh := all_ones (n:=k) (y:=b-1) (z:=0) (by rwa [add_zero,Nat.sub_add_cancel hb])
  rw [show ones 0=0 by decide +kernel,add_zero] at hh
  exact Nat.add_le_add_right hh _

theorem pair_range {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) :
    ∑ i ∈ range (2*n), f i = ∑ i ∈ range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,sum_range_succ,
      sum_range_succ,ih,sum_range_succ _ n,add_assoc]

variable {R : Type*} [Ring R] {W : ℕ → AddSubgroup R} {x : ℕ → R}
def advance (x : ℕ → R) (i : ℕ) := x (i+1)

theorem Weights.next (g : Weights W x) : Weights W (Slope.advance x) where
  unit := g.unit
  anti := g.anti
  mul := g.mul
  letters := fun i => g.letters (i+1)

theorem Weights.estimate_product (g : Weights W x)
    {i j a : ℕ} (hi : 0 < i) (hj : 0 < j)
    (h₁ : qc x (2*a) (2*i) - qc (Slope.advance x) a i ∈ W (extra i))
    (h₂ : pc x (2*j) - pc (Slope.advance x) j ∈ W (extra j)) :
    qc x (2*a) (2*i) * pc x (2*j) - qc (Slope.advance x) a i * pc (Slope.advance x) j ∈
      W (extra (i+j)) := by
  have hx := (g.both (2*j)).1
  rw [doubling_ones] at hx
  have hm := g.anti (extra_add (j:=j) hi) (g.mul h₁ hx)
  have he : extra (i+j) ≤ ones i + extra j := by rw [add_comm i,add_comm (ones i)]; exact extra_add hj
  have hn := g.anti he (g.mul ((g.next.both i).2 a) h₂)
  have hh := (W _).add_mem hm hn
  rwa [sub_mul,mul_sub,sub_add_sub_cancel] at hh

end UnitDistance.BinaryTower.Slope
