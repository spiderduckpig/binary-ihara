module

public import UnitDistance.Ihara.Eight.Conjugate
public import UnitDistance.Ihara.Eight.Prices.Delay
public import UnitDistance.Ihara.Three.Bianchi
public import UnitDistance.Ihara.Three.Inverse

@[expose] public section

/-!
# Initial products in the single-row filtration

The inverse Taylor coefficient with a consecutive block of set bits
lifts their ordered product. A surviving split pays the shifted
derivative order. After the last block the split is impossible and
that lift lies in every delay space.
-/
namespace UnitDistance.Ihara.Eight
open Three Three.Operators MulOpposite PowerSeries
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

variable {K B ι : Type} [Field K] [Ring B] [CharP B 2] [Algebra K B]
    {F : Flag K B} {x : ℕ → B} {D : ℕ → ℕ → ι → B}
    {S i k b p q n d : ℕ}

theorem product_degree (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1) (n : ℕ) :
    initialP x n ∈ F n := by
  induction n with
  | zero => rw [hf.whole]; trivial
  | succ n ih =>
    rw [initialP]
    have hm := hf.mul (hx n) ih
    rwa [Nat.add_comm] at hm

private theorem block_lt (k n : ℕ) : 2*2^k-2^(k+1-n) < 2*2^k :=
  Nat.sub_lt (by positivity) (by positivity)

theorem stage_order (d : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q) (hn : Prices.stage p q ≠ p+1) :
    (d + Prices.bonus p + Prices.stage p q + q - 1) + 1 ≤
      d + 2*Prices.stage p q + (if Prices.stage p q = p then 1 else 0) := by
  unfold Prices.bonus Prices.stage at *
  split_ifs at * <;> omega

variable (h : Laws F x D S) (hf : Ranks.Filtered F) (hki : k ≤ i)
    (hb : cut.a*2^i + 2*S < cut.b*b)
    (hd : k < i → 2^(k+1) ∣ b) (he : k = i → b = 3*2^i)
include h hf hki hb hd he

theorem base_degree
    (hpay : ∀ u v, u+v = b+2^k → ¬ aboveCut S i u → ¬ aboveCut S k v →
      d ≤ High.weight i u + High.weight k v) (hd' : 1 ≤ d) :
    D i (b+2^k) ∈ earlier K D S i (b+2^k) ⊔ Ranks.W F (d-1) := by
  have ht := isolate_short h hki hb hd he hf (p:=d-1) (n:=0) (by positivity)
    (fun u v huv hu hv => by
      rw [Nat.sub_add_cancel hd']
      exact hpay u v huv hu hv)
  rw [show unop (coeff 0 (P x).inv) = 1 from Leading.invSeq_zero x,one_smul] at ht
  exact ht

theorem block_admits (hn : n ≤ k+1)
    (hpay : ∀ u v, u+v = b+2^k+(2*2^k-2^(k+1-n)) → ¬ aboveCut S i u → ¬ aboveCut S k v →
      (d+n+q-1)+1 ≤ High.weight i u + High.weight k v) :
    Admits F (earlier K D S i (b+2^k)) (D i (b+2^k)) d q n (initialP (back x k) n) := by
  refine ⟨product_degree hf (fun j => h.letter (k-j)) _,_,
    inv_block hf h.letter hn (fun _ _ => rfl),?_⟩
  exact isolate_short h hki hb hd he hf (block_lt _ _) hpay

theorem block_exact (hn : n ≤ k+1)
    (hpay : ∀ u v, u+v = b+2^k+(2*2^k-2^(k+1-n)) → ¬ aboveCut S i u → ¬ aboveCut S k v →
      False) (d q : ℕ) :
    Admits F (earlier K D S i (b+2^k)) (D i (b+2^k)) d q n (initialP (back x k) n) := by
  refine ⟨product_degree hf (fun j => h.letter (k-j)) _,_,
    inv_block hf h.letter hn (fun _ _ => rfl),?_⟩
  exact Submodule.mem_sup_left (isolate_dead h hki hb hd he (block_lt _ _) hpay)

end
end UnitDistance.Ihara.Eight
