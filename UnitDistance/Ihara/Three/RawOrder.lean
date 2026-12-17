module

public import UnitDistance.Ihara.Three.RawOrderSupport

@[expose] public section

/-!
# Raw Taylor order just above three times the top power

Keep the top I fixed as the gap in binary positions decreases. The induction
allows a Taylor-index deficit i and an excess d in the weight. For a nonzero
deficit a low bit of I−i is split off. At i=0 we instead commute with the
lowest bit of d. Lucas's bit test bounds the deficit spent in a product.
-/
namespace UnitDistance.Ihara.Three
open UnitDistance.BinaryTower Slope
open Slope.Weights (shiftLetters)
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

variable {R : Type*} [Ring R] [CharP R 2] {W : ℕ → AddSubgroup R} {x : ℕ → R}

private def Previous (W : ℕ → AddSubgroup R) (x : ℕ → R) (L j : ℕ) : Prop :=
  ∀ i d, i+d ≤ 2^(L+1) → i < 2^(L+(j+1)) →
    value (series x) (2^(L+(j+1))-i) (3*2^(L+(j+1))+d) ∈ W (j+4)

/-- A small Taylor index on the left. The cap on the right may be
halved at zero excess since in this case the index is strictly below I. -/
private theorem small_first (g : Weights W x) {L j : ℕ} (ih : Previous W x L j)
    {d J c : ℕ} (hJ : 0 < J) (hu : J ≤ 2^L) (hc : c ≤ 2^(L+(j+1)))
    (hd : 2^(L+(j+1))-c+d ≤ 2^(L+1)) (he : 0 < d ∨ c < 2^(L+(j+1)))
    (hb : c &&& J = 0) :
    value (series x) (J+c) (3*2^(L+(j+1))+d) ∈ W (j+1+4) := by
  let I := 2^(L+(j+1))
  let T := W (j+1+4)
  have hjoin : value (series x) (J+c) (3*I+d) -
      (if bit c (3*I+d) then value (series x) J (3*I+d) else 0) ∈ T := by
    refine substitute_bits (series x) T ?_ hb
    intro i hi y z hyz hiy
    have h := bit_le hiy
    have hz : 0 < c-i := by omega
    by_cases hv : z < 3*I
    · have hy := High.weight_support g L y J hJ hu
      rcases he with hp|hp
      · have hh := High.weight_support g (L+(j+1)) z (c-i) hz (by omega)
        have hw := split_cost L (j+1) 2 y z 1 le_rfl hv (by omega)
        exact g.anti (show j+1+4 ≤ _ by omega) (g.mul hy hh)
      · have hh := weight_support_lt g (L+j) z hz (by
          rw [Nat.add_assoc]; omega)
        have hI : I = 2^(L+j)*2 := by unfold I; rw [← Nat.add_assoc,pow_succ]
        have hw := split_cost L j 5 y z 0 (by decide) (by omega) (by omega)
        exact g.anti (show j+1+4 ≤ _ by omega) (g.mul hy hh)
    · have hh := ih (I-(c-i)) (z-3*I) (by omega) (by omega)
      change value (series x) (I-(I-(c-i))) (3*I+(z-3*I)) ∈ W (j+4) at hh
      rw [show I-(I-(c-i))=c-i by omega,show 3*I+(z-3*I)=z by omega] at hh
      have hy : value (series x) J y ∈ W 1 := by rw [qc_value x hJ]; exact g.aug _ _
      exact g.anti (show j+1+4 ≤ 1+(j+4) by omega) (g.mul hy hh)
  have hs : (if bit c (3*I+d) then value (series x) J (3*I+d) else 0) ∈ T := by
    split
    · exact g.anti (small_cost L (j+1) d (by omega))
        (High.weight_support g L (3*I+d) _ hJ hu)
    · exact T.zero_mem
  have hh := T.add_mem hjoin hs
  rwa [sub_add_cancel] at hh

/-- Commuting a small bit past I isolates the coefficient at I. -/
private theorem power_case (g : Weights W x) {L j : ℕ} (ih : Previous W x L j)
    {d : ℕ} (hd : d ≤ 2^L) :
    value (series x) (2^(L+(j+1))) (3*2^(L+(j+1))+d) ∈ W (j+1+4) := by
  by_cases h : d=0
  · rw [h,add_zero,boundary]
    exact (W _).zero_mem
  let I := 2^(L+(j+1))
  let T := W (j+1+4)
  have hI : 2^L < I := Nat.pow_lt_pow_right (by decide) (by omega)
  have hp : 0 < I := by unfold I; positivity
  obtain ⟨J,hJ,hJd,hv,_⟩ := split_low (show 0 < d by omega) (hd.trans_lt hI)
  have hu := hJd.trans hd
  have hb : J &&& I = 0 := clear_smaller (hu.trans_lt hI)
  have hs := small_first g ih hJ hu (c:=I) (d:=d) le_rfl
    (by rw [Nat.sub_self,zero_add,pow_succ]; omega)
    (Or.inl (by omega)) ((Nat.and_comm I J).trans hb)
  have hjoin : value (series x) (I+J) (3*I+d) -
      (if bit J (3*I+d) then value (series x) I (3*I+d) else 0) ∈ T := by
    refine substitute (series x) hp T ?_ hb
    intro i hi y z hyz
    have hz : 0 < J-i := by omega
    by_cases hy : y < 3*I
    · have hh := High.weight_support g (L+(j+1)) y _ hp le_rfl
      have hg := High.weight_support g L z (J-i) hz (by omega)
      have hw := split_cost L (j+1) 2 z y 1 le_rfl hy (by omega)
      exact g.anti (show j+1+4 ≤ _ by omega) (g.mul hh hg)
    · have hh := ih 0 (y-3*I) (by rw [pow_succ]; omega) hp
      change value (series x) (I-0) (3*I+(y-3*I)) ∈ W (j+4) at hh
      rw [Nat.sub_zero,show 3*I+(y-3*I)=y by omega] at hh
      have hg : value (series x) (J-i) z ∈ W 1 := by rw [qc_value x hz]; exact g.aug _ _
      exact g.anti (show j+1+4 ≤ j+4+1 by omega) (g.mul hh hg)
  rw [ite_eq_left hv,Nat.add_comm I J] at hjoin
  have ht := T.sub_mem hs hjoin
  rwa [sub_sub_cancel] at ht

theorem raw_order (g : Weights W x) (L j i d : ℕ) (hs : i+d ≤ 2^L) (hi : i < 2^(L+j)) :
    value (series x) (2^(L+j)-i) (3*2^(L+j)+d) ∈ W (j+4) := by
  induction j generalizing L i d with
  | zero =>
    simp only [Nat.add_zero] at hi ⊢
    have hp : 0 < 2^L-i := by omega
    by_cases hd : 0 < d
    · exact g.anti (weight_ge_of_lt (by omega : 3*2^L < 3*2^L+d))
        (High.weight_support g L _ _ hp (by omega))
    rw [show d=0 by omega,add_zero]
    by_cases hh : i=0
    · rw [hh,Nat.sub_zero,boundary]
      exact (W _).zero_mem
    cases L with
    | zero => rw [pow_zero] at hi; omega
    | succ L =>
      have hu := weight_support_lt g L (3*2^(L+1)) hp (by omega)
      have hw := small_cost L 1 0 (by decide)
      rw [add_zero] at hw
      exact g.anti (show 0+4 ≤ _ by omega) hu
  | succ j ih =>
    have ih' : Previous W x L j := by
      intro a e ha he
      rw [show L+(j+1)=L+1+j by omega] at he ⊢
      exact ih _ _ _ ha he
    by_cases hh : i=0
    · rw [hh,Nat.sub_zero]
      exact power_case g ih' (by omega)
    obtain ⟨J,hJ,hJi,_,hc⟩ := split_low (show 0 < i by omega) hi
    have ht : 2^L*2 ≤ 2^(L+(j+1)) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h := small_first g ih' (d:=d) hJ (hJi.trans (by omega)) (by omega)
      (by rw [pow_succ 2 L]; omega) (Or.inr (by omega)) hc
    rwa [Nat.add_sub_of_le (by omega : J ≤ 2^(L+(j+1))-i)] at h

theorem scale_value (g : Weights W x) (L j : ℕ) :
    value (series x) (2^(L+j)) (2^L*(3*2^j+1)) ∈ W (j+4) := by
  have h := raw_order g L j 0 (2^L) (by omega) (by positivity)
  rw [Nat.sub_zero] at h
  rw [show 2^L*(3*2^j+1) = 3*2^(L+j)+2^L by rw [pow_add]; ring]
  exact h

theorem scale_depth (g : Weights W x) (i L j : ℕ) :
    atScale (shiftLetters x i) L j (3*2^j+1) ∈ W (j+4) := by
  have h := scale_value (g.shifted i) L j
  rw [qc_value _ (by positivity)] at h
  exact h

end
end UnitDistance.Ihara.Three
