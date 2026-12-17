module

public import UnitDistance.Ihara.Eight.Earlier.Basic

@[expose] public section

/-!
# Which Taylor rows can increase the cost?

Above the sum of two pole bounds, a surviving multiplier forces its
right factor above the other bound. Commutation at the lowest bit
then recovers the whole row from earlier positions. At a multiple
of the top, idempotence handles the even case and normalization the
odd case. Thus only a narrow interval needs to be priced.
-/
namespace UnitDistance.Ihara.Eight
open Three Three.Operators Ranks Finset
open UnitDistance.BinaryTower.Slope (bit bit_mul)
set_option autoImplicit false
noncomputable section

variable {K B ι : Type} [Field K] [Ring B] [Algebra K B]
    {F : Flag K B} {x : ℕ → B} {D : ℕ → ℕ → ι → B}
    {S L i j k m v w : ℕ} {t : ℚ}

/-- A Taylor product at an earlier position is either zero on the
left or already above the cut on the right. -/
theorem Laws.entry_mem_earlier (h : Laws F x D S)
    (hp : j < i ∨ j = i ∧ v < w) (hb : cut.a*(2^j+2^k)+2*S < cut.b*w) :
    entry x (2^k) v (w-v) • D j v ∈ earlier K D S i w := by
  by_cases hv : aboveCut S j v
  · exact earlier_stable K D S i w _ _ (mem_earlier hp hv)
  have hu : aboveCut S k (w-v) := by
    unfold aboveCut at hv ⊢
    rw [Nat.mul_add] at hb
    rw [Nat.mul_sub]
    omega
  rw [h.pole k v _ hu,zero_smul]
  exact Submodule.zero_mem _

private theorem top_gt_two (ha : aboveCut S i (m*2^i)) : 2 < m := by
  unfold aboveCut at ha
  by_contra! hm
  have hl := Nat.mul_le_mul_right (2^i) cut.lo.le
  have hb := Nat.mul_le_mul_left cut.b (Nat.mul_le_mul_right (2^i) hm)
  rw [Nat.mul_assoc] at hl
  rw [Nat.mul_left_comm cut.b 2] at hb
  omega

/-- Extract the lowest bit up to the top and rule out odd multiples
of the top before applying any numerical weight bounds. -/
private theorem Laws.parity (h : Laws F x D S)
    (ha : aboveCut S i w) (hne : D i w ∉ earlier K D S i w) :
    ∃ k m, k ≤ i ∧ w = m*2^k ∧ ((k < i ∧ m%2 = 1) ∨ (k = i ∧ m%2 = 0)) := by
  by_cases hd : 2^i ∣ w
  · obtain ⟨m,hm⟩ := hd
    rw [Nat.mul_comm] at hm
    subst w
    rcases Nat.mod_two_eq_zero_or_one m with ho|ho
    · exact ⟨i,m,le_rfl,rfl,.inr ⟨rfl,ho⟩⟩
    have h₂ := top_gt_two ha
    exact (hne (by rw [h.odd i m (by omega) ho]; exact Submodule.zero_mem _)).elim
  have h0 : w ≠ 0 := fun he => hd (he ▸ dvd_zero _)
  obtain ⟨k,m,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd h0
  have hk : k < i := by
    by_contra! hki
    rw [he] at hd
    exact hd (dvd_mul_of_dvd_left (pow_dvd_pow 2 hki) _)
  exact ⟨k,m,hk.le,he.trans (Nat.mul_comm _ _),.inl ⟨hk,Nat.odd_iff.mp ho⟩⟩

variable [CharP B 2]

/-- Use idempotence on an even top multiple and commutation at a lower
odd bit. In both cases we isolate exactly one copy of the current row. -/
theorem Laws.mem_earlier_wide (h : Laws F x D S) (hk : k ≤ i)
    (ho : (k < i ∧ m%2 = 1) ∨ (k = i ∧ m%2 = 0))
    (hb : cut.a*(2^i+2^k)+2*S < cut.b*(m*2^k)) :
    D i (m*2^k) ∈ earlier K D S i (m*2^k) := by
  have hl : (∑ v ∈ range (m*2^k), entry x (2^k) v (m*2^k-v) • D i v) ∈
      earlier K D S i (m*2^k) :=
    Submodule.sum_mem _ fun v hv => h.entry_mem_earlier (.inr ⟨rfl,mem_range.mp hv⟩) hb
  rcases hk.eq_or_lt with he|hlt
  · subst k
    have hz : ¬ bit (2^i) (m*2^i) := by
      rw [Nat.mul_comm m,bit_mul]
      omega
    have hh := congrFun (h.idem i) (m*2^i)
    rw [T_split,ite_eq_right hz,add_zero] at hh
    rwa [hh] at hl
  · have hz : bit (2^k) (m*2^k) := by
      rw [Nat.mul_comm m,bit_mul]
      omega
    have hr : T x (2^i) (D k) (m*2^k) ∈ earlier K D S i (m*2^k) := by
      rw [T_apply]
      rw [Nat.add_comm (2^i) (2^k)] at hb
      exact Submodule.sum_mem _ fun v _ => h.entry_mem_earlier (.inl hlt) hb
    rw [h.comm i k,T_split,ite_eq_left hz] at hr
    have hh := Submodule.sub_mem _ hr hl
    rwa [add_sub_cancel_left] at hh

theorem Laws.inc_zero_wide (h : Laws F x D S) (hk : k ≤ i)
    (ho : (k < i ∧ m%2 = 1) ∨ (k = i ∧ m%2 = 0))
    (hb : cut.a*(2^i+2^k)+2*S < cut.b*(m*2^k)) :
    inc F (earlier K D S i (m*2^k)) (D i (m*2^k)) t L = 0 :=
  inc_zero_of_mem (earlier_stable K D _ _ _) (h.mem_earlier_wide hk ho hb)

/-- A new row has the required parity, lies in the narrow interval,
and its capped binary weight fits the precision. -/
theorem Laws.narrow (h : Laws F x D S) (hf : Filtered F) (hl : F L = ⊥)
    (hi : S < 2^i) (ha : aboveCut S i w) (hne : D i w ∉ earlier K D S i w) :
    ∃ k m, k ≤ i ∧ w = m*2^k ∧ ((k < i ∧ m%2 = 1) ∨ (k = i ∧ m = 4)) ∧
      cut.b*w ≤ cut.a*(2^i+2^k)+2*S ∧ High.weight (i-k) m ≤ L := by
  obtain ⟨k,m,hk,hw,ho⟩ := h.parity ha hne
  subst w
  have hb : cut.b*(m*2^k) ≤ cut.a*(2^i+2^k)+2*S :=
    le_of_not_gt fun hwide => hne (h.mem_earlier_wide hk ho hwide)
  refine ⟨k,m,hk,rfl,?_,hb,?_⟩
  · rcases ho with hodd|⟨he,hev⟩
    · exact .inl hodd
    subst k
    have h₂ := top_gt_two ha
    have h₆ : m < 6 := by
      by_contra! h₆
      have hl := Nat.mul_le_mul_right (2^i) (show cut.a+1 ≤ 3*cut.b from cut.hi)
      have hu := Nat.mul_le_mul_left cut.b (Nat.mul_le_mul_right (2^i) h₆)
      rw [Nat.add_mul,one_mul,Nat.mul_assoc] at hl
      rw [Nat.mul_left_comm cut.b 6] at hu
      rw [Nat.mul_add] at hb
      omega
    exact .inr ⟨rfl,by omega⟩
  · have hw := High.weight_scale k (i-k) m
    rw [Nat.add_sub_of_le hk,Nat.mul_comm (2^k)] at hw
    rw [← hw]
    by_contra! hv
    apply hne
    rw [h.zero_of_weight hf hl hv]
    exact Submodule.zero_mem _

theorem Laws.inc_narrow (h : Laws F x D S) (hf : Filtered F) (hl : F L = ⊥)
    (hi : S < 2^i) (ha : aboveCut S i w)
    (hne : inc F (earlier K D S i w) (D i w) t L ≠ 0) :
    ∃ k m, k ≤ i ∧ w = m*2^k ∧ ((k < i ∧ m%2 = 1) ∨ (k = i ∧ m = 4)) ∧
      cut.b*w ≤ cut.a*(2^i+2^k)+2*S ∧ High.weight (i-k) m ≤ L :=
  h.narrow hf hl hi ha (fun he => hne (inc_zero_of_mem (earlier_stable K D S i w) he))

end
end UnitDistance.Ihara.Eight
