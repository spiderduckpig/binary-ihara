module

public import UnitDistance.BinaryTower.Transition

@[expose] public section

/-! A range estimate for the two Taylor expansions in the transition
equation. -/
namespace UnitDistance.BinaryTower.Slope
open PowerSeries Finset
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

variable {R : Type*} [Ring R]

def FlowRange (P : (PowerSeries R)ˣ) (W : ℕ → AddSubgroup R) (L : ℕ) : Prop :=
  ∀ a b, 0 < a → value P a b ∈ W 1 ∧ (L*a < b → value P a b = 0)

theorem factor_rule {P H S : (PowerSeries R)ˣ} (he : H.val * S.val = P.val) (a : ℕ) :
    flow P a * H.val =
      (∑ i ∈ range a, D i H.val * flow S (a-i)) + D a H.val := by
  have ha : flow P a * H.val = D a P.val * S.inv := by
    rw [← flow_right P a]
    conv => rhs; rw [← he]
    rw [← mul_assoc,mul_assoc _ S.val,S.val_inv,mul_one]
  rw [ha,← he,D_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ,add_mul,sum_mul,Nat.sub_self,D_zero,mul_assoc _ S.val,
    S.val_inv,mul_one]
  refine congrArg (· + D a H.val) (Finset.sum_congr rfl ?_)
  exact fun i _ => mul_assoc _ _ _

variable [CharP R 2] {W : ℕ → AddSubgroup R} {x : ℕ → R} {L : ℕ}

theorem Weights.flow_range (g : Weights W x) (hn : W (L+1) = ⊥) :
    FlowRange (series x) W L := by
  intro a b ha
  refine ⟨by rw [qc_value x ha]; exact g.aug _ _,fun hb => ?_⟩
  have hu : L+1 ≤ need a b := by
    by_contra! he
    exact hb.not_ge ((need_mul ha b).trans (Nat.mul_le_mul_right _ (by omega)))
  have ht := g.anti hu (g.support ha b _ ha le_rfl)
  rwa [hn,AddSubgroup.mem_bot] at ht

theorem FlowRange.inflate {P : (PowerSeries R)ˣ} (g : FlowRange P W L) :
    FlowRange (inflateUnit P) W L := by
  intro a b ha
  unfold value
  rcases Nat.mod_two_eq_zero_or_one a with ho|ho
  · obtain ⟨u,rfl⟩ : ∃ u, a=2*u := ⟨a/2,by omega⟩
    rw [flow_even]
    rcases Nat.mod_two_eq_zero_or_one b with hm|hm
    · obtain ⟨v,rfl⟩ : ∃ v, b=2*v := ⟨b/2,by omega⟩
      rw [inflate_even]
      have hh := g u v (by omega)
      refine ⟨hh.1,fun h => hh.2 ?_⟩
      rw [Nat.mul_left_comm L] at h
      omega
    rw [inflate_odd _ hm]
    exact ⟨AddSubgroup.zero_mem _,fun _ => rfl⟩
  rw [flow_odd _ ho,map_zero]
  exact ⟨AddSubgroup.zero_mem _,fun _ => rfl⟩

theorem Weights.step {P H S : (PowerSeries R)ˣ} (g : Weights W x)
    (hp : FlowRange P W L) (hs : FlowRange S W L)
    (he : H.val * S.val = P.val)
    {a b n d : ℕ} (hh : ∀ i, d < i → coeff i H.val ∈ W n)
    (ha : 0 < a) (hb : bit a b) (ht : d+L*a < b) :
    coeff b H.val ∈ W (n+1) := by
  have hl : coeff b (flow P a * H.val) ∈ W (n+1) := by
    rw [coeff_mul,Nat.add_comm n]
    apply AddSubgroup.sum_mem
    intro p h
    have := mem_antidiagonal.mp h
    by_cases hm : L*a < p.1
    · rw [show coeff p.1 (flow P a) = 0 from (hp a _ ha).2 hm,zero_mul]
      exact AddSubgroup.zero_mem _
    exact g.mul (hp a _ ha).1 (hh _ (by omega))
  have hr : coeff b (∑ i ∈ range a, D i H.val * flow S (a-i)) ∈ W (n+1) := by
    rw [map_sum]
    apply AddSubgroup.sum_mem
    intro i hi
    have := mem_range.mp hi
    rw [coeff_mul]
    apply AddSubgroup.sum_mem
    intro p h
    have := mem_antidiagonal.mp h
    have hn := hs (a-i) p.2 (by omega)
    by_cases hm : L*(a-i) < p.2
    · rw [show coeff p.2 (flow S (a-i)) = 0 from hn.2 hm,mul_zero]
      exact AddSubgroup.zero_mem _
    rw [D_bit]
    split
    · have := Nat.mul_le_mul_left L (Nat.sub_le a i)
      exact g.mul (hh _ (by omega)) hn.1
    rw [zero_mul]
    exact AddSubgroup.zero_mem _
  rw [factor_rule he,map_add,D_bit,ite_eq_left hb] at hl
  have hh' := (W _).sub_mem hl hr
  rwa [add_sub_cancel_left] at hh'

end
end UnitDistance.BinaryTower.Slope
