module

public import UnitDistance.Ihara.Three.Presentation
public import UnitDistance.Ihara.High.Period

@[expose] public section

/-!
# A finite presentation approaching the break three

Choose a denominator one bit longer than the requested precision.
Below the cut index this leaves exactly numerator 3·2ʲ + 1. Above it,
any extra numerator has a block of L+1 consecutive ones under its
leading bit, so its ordinary length excludes it at precision L.
-/

namespace UnitDistance.Ihara.Three
open UnitDistance.BinaryTower (ones ones_step ones_block)
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem ones_pred (j : ℕ) : ones (2^j - 1) = j := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have h : 0 < 2^j := by positivity
    rw [pow_succ,ones_step,show (2^j*2-1)%2 = 1 by omega,
      show (2^j*2-1)/2 = 2^j-1 by omega,ih,Nat.add_comm]

private theorem scale (d a : ℕ) (hd : 0 < d) :
    (3*d-1)*a + a = d*(3*a) := by
  have h : 3*d - 1 + 1 = 3*d := by omega
  have h' := congrArg (· * a) h
  rw [Nat.add_mul,one_mul] at h'
  rw [h']
  ring

theorem numerator_weight {j : ℕ} (hj : 0 < j) : High.weight j (num j) = 4 := by
  have h : 1 < 2^j := Nat.one_lt_two_pow hj.ne'
  rw [High.weight,num,show 3*2^j+1 = 1+2^j*3 by ring,
    Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
  decide +kernel

private theorem late {j L m : ℕ} (hj : L+1 < j)
    (hl : (3*2^(L+1)-1)*2^j < 2^(L+1)*m)
    (hu : m < 3*2^j) : L < High.weight j m := by
  obtain ⟨k,rfl⟩ : ∃ k, j = (L+1)+k := ⟨j-(L+1),by omega⟩
  let d : ℕ := 2^(L+1)
  have hd : 0 < d := by unfold d; positivity
  have he : 2^(L+1+k) = d*2^k := pow_add _ _ _
  rw [he] at hl hu
  have ha : 2^k * (3*d-1) < m := by
    apply Nat.lt_of_mul_lt_mul_left (a:=d)
    rw [show d * (2^k * (3*d-1)) = (3*d-1) * (d * 2^k) by ring]
    exact hl
  let x := m - 2^k * (3*d-1)
  have e₁ : 2^k * (3*d-1) + 2^k = 3 * (d * 2^k) := by
    rw [Nat.mul_comm,scale d _ hd]; ring
  have e₂ : 2^k * (d-1) + 2^k = d * 2^k := by
    rw [← Nat.mul_succ, show (d-1).succ = d by omega,Nat.mul_comm]
  have hx : x < 2^k := by unfold x; omega
  have hb : x + 2^k * (d-1) < 2^(L+1+k) := by omega
  have hm : m = x + 2^k * (d-1) + 2^(L+1+k)*2 := by unfold x; omega
  have hones : ones (d-1) = L+1 := ones_pred _
  rw [hm,High.Profile.weight_two hb,ones_block k x _ hx,hones]
  omega

theorem labels {L j m : ℕ} (hL : 4 ≤ L) :
    High.label (near L) L j m ↔ j < L+2 ∧ m = num j := by
  let d := 2^(L+1)
  have hd : 1 < d := Nat.one_lt_two_pow (by omega)
  have hs := scale d (2^j) (by omega)
  have hs' := scale d (2^j+1) (by omega)
  have ht' : (3*d-1)*(2^j+1) + (2^j+1) = d*(3*2^j)+3*d := by
    rw [hs']; ring
  by_cases hj : j = 0
  · subst j
    simp [High.label,num]
  have he : 2^j%2 = 0 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [pow_succ]; omega
  constructor
  · rintro (⟨rfl,_⟩|⟨_,hodd,hl,hu,hw⟩)
    · contradiction
    change (3*d-1)*2^j < d*m at hl
    change d*m ≤ (3*d-1)*(2^j+1) at hu
    have ht : m < 3*2^j+3 := by
      have hm : d*m < d*(3*2^j+3) := by
        rw [show 3*2^j+3 = 3*(2^j+1) by ring,← hs']
        exact hu.trans_lt (Nat.lt_add_of_pos_right (Nat.succ_pos _))
      exact Nat.lt_of_mul_lt_mul_left hm
    by_cases hi : j ≤ L+1
    · have hi' : 2^j ≤ d := Nat.pow_le_pow_right (by decide) hi
      have hm : 3*2^j < m+1 := by
        apply Nat.lt_of_mul_lt_mul_left (a:=d)
        rw [Nat.mul_succ]; omega
      unfold num; omega
    have hi' : d * 2 ≤ 2^j := by
      change 2^(L+1) * 2 ≤ 2^j
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hm : m < 3*2^j+1 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=d)
      rw [Nat.mul_succ]; omega
    exact (Nat.not_lt_of_ge hw (late (by omega) hl (by omega))).elim
  · rintro ⟨hi,rfl⟩
    have hi' : 2^j ≤ d := Nat.pow_le_pow_right (by decide) (by omega)
    refine Or.inr ⟨by omega,?_,?_,?_,(numerator_weight (by omega)).le.trans hL⟩
    · unfold num; omega
    · change (3*d-1)*2^j < d*(3*2^j+1)
      rw [Nat.mul_succ,← hs]
      exact (Nat.le_add_right _ _).trans_lt (Nat.lt_add_of_pos_right (by omega))
    · change d*(3*2^j+1) ≤ (3*d-1)*(2^j+1)
      rw [Nat.mul_succ]; omega

end UnitDistance.Ihara.Three
