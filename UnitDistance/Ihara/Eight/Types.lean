module

public import UnitDistance.Ihara.Eight.TypeIndex
public import UnitDistance.Ihara.Three.ExtraCoins

@[expose] public section

/-!
# The scaled companion inequalities

At distance p from the next occupied bit, the excess above that bit
is a positive multiple of 2^(k-p) in numerator units. This leaves
room for the two slack terms in the Taylor identities.
-/

namespace UnitDistance.Ihara.Eight
set_option autoImplicit false

/-- The initial constant row has nine further levels. In particular,
the terminal companion always uses a strictly smaller bit. -/
theorem typeIndex_terminal_pos {L j m : ℕ} (h : High.label cut L j m)
    (hp : Code.p (typeIndex j m) = 0) : 0 < j := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hj,_⟩
  · exact False.elim ((by decide +kernel : Code.p (typeIndex 0 4) ≠ 0) hp)
  exact hj

theorem typeIndex_terminal_lt {L i j k m : ℕ} (h : High.label cut L j m)
    (hp : Code.p (typeIndex j m) = 0) (hi : i = j+k) : k < i := by
  have := typeIndex_terminal_pos h hp
  omega

private theorem scale_slack {a b c k p S : ℕ} (h : b < (c-a)*2^p)
    (hp : p ≤ 9) (hk : 10 ≤ k) (hs : 2*S < 2^(k-10)) :
    a*2^k + b*2^(k-p) + 2*S < c*2^k := by
  have hh : 2*S < 2^(k-p) :=
    hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hd := Nat.mul_le_mul_right (2^(k-p)) (show b+1 ≤ (c-a)*2^p from h)
  rw [Nat.add_mul,one_mul,Nat.mul_assoc (c-a),← pow_add,
    Nat.add_sub_of_le (by omega : p ≤ k),Nat.sub_mul] at hd
  omega

theorem companion_scaled {L i j k m S : ℕ} (h : High.label cut L j m)
    (ha : Code.anchor (typeIndex j m) = false) (hi : i = j+k)
    (hk : 10 ≤ k) (hs : 2*S < 2^(k-10)) :
    let p := Code.p (typeIndex j m)
    let B := (m-1)*2^k
    p ≤ 9 ∧ cut.a*2^i + cut.b*2^(k-p) + 2*S < cut.b*B ∧
    (k < i → 2^(k+1) ∣ B) ∧ (k = i → B = 3*2^i) ∧
    High.weight i (B-2*2^k)+3 = Code.shift (typeIndex j m) := by
  subst i
  obtain ⟨_,hp,_,hd,_,hw⟩ := typeIndex_companion h ha
  refine ⟨hp,?_,?_,?_,?_⟩
  · simpa only [pow_add,Nat.mul_assoc] using scale_slack hd hp hk hs
  · intro hki
    have ho : m%2 = 1 := by rcases h with ⟨h,_⟩ | ⟨_,h,_⟩ <;> omega
    obtain ⟨x,hx⟩ : 2 ∣ m-1 := by omega
    rw [hx,pow_succ]
    exact ⟨x,by ring⟩
  · intro hki
    have h0 : j = 0 := by omega
    subst j
    have hm : m = 4 := by rcases h with ⟨_,h⟩ | ⟨h,_⟩ <;> omega
    rw [hm,Nat.zero_add]
  · rw [← Nat.sub_mul,show m-1-2 = m-3 by omega,Nat.add_comm j k,
      Three.extra_weight_scale,hw]

end UnitDistance.Ihara.Eight
