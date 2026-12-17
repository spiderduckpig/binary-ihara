module

public import UnitDistance.Ihara.Eight.Conjugate
public import UnitDistance.Ihara.Three.Inverse

@[expose] public section

/-!
# Single-letter initials of the inverse sequence

Each power of two selects a one-letter block. In an isolated row
identity this yields a delayed multiple for any valid cost bound on
the opposite side. With no surviving splits the multiple is exact.
-/

namespace UnitDistance.Ihara.Eight
open Three Three.Operators MulOpposite PowerSeries
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

variable {K B ι : Type} [Field K] [Ring B] [CharP B 2] [Algebra K B]
    {F : Flag K B} {x : ℕ → B} {D : ℕ → ℕ → ι → B} {S i j k b d q : ℕ}

theorem inv_power (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1) (j : ℕ) :
    unop (coeff (2^j) (P x).inv) - x j ∈ F 2 := by
  have h := inv_block (z:=fun i => x (j-i)) (k:=j) (r:=1) hf hx (by omega) (fun _ _ => rfl)
  rw [Nat.add_sub_cancel,show 2*2^j-2^j=2^j by omega,
    initialP,initialP,mul_one,Nat.sub_zero] at h
  exact h

variable (h : Laws F x D S) (hf : Ranks.Filtered F)
    (hki : k ≤ i) (hb : cut.a*2^i + 2*S < cut.b*b)
    (hd : k < i → 2^(k+1) ∣ b) (he : k = i → b = 3*2^i)
include h hf hki hb hd he

theorem power_admits (hj : j ≤ k)
    (hpay : ∀ u v, u+v=b+2^k+2^j → ¬ aboveCut S i u → ¬ aboveCut S k v →
      d+q+1 ≤ High.weight i u + High.weight k v) :
    Admits F (earlier K D S i (b+2^k)) (D i (b+2^k)) d q 1 (x j) := by
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have h₁ : 0 < 2^k := by positivity
  refine ⟨h.letter j,_,inv_power hf h.letter j,?_⟩
  rw [show d+1+q-1=d+q by omega]
  exact isolate_short h hki hb hd he hf (n:=2^j) (by omega) hpay

theorem power_dead (hj : j ≤ k)
    (hpay : ∀ u v, u+v=b+2^k+2^j → ¬ aboveCut S i u → ¬ aboveCut S k v → False)
    (d q : ℕ) :
    Admits F (earlier K D S i (b+2^k)) (D i (b+2^k)) d q 1 (x j) :=
  power_admits h hf hki hb hd he hj (fun _ _ heq hu hv => (hpay _ _ heq hu hv).elim)

end
end UnitDistance.Ihara.Eight
