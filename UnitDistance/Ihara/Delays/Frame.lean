module

public import UnitDistance.Ihara.Delays.Mass
public import UnitDistance.BinaryTower.DirectLinear

@[expose] public section

/-!
# Ordered multipliers for one row

Each source coordinate may choose its own ordered lifts and its own finite
index set. Only the weights of the specified factors enter the price.
-/

namespace UnitDistance.Ihara.Delays
open UnitDistance.BinaryTower Bill Bill.PBW DirectGrowth Finset Module
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

variable {k B : Type} [Field k] [Ring B] [Algebra k B]
    {F : ℕ → Submodule k B} {m : ℕ} {t : ℚ}

structure Frame (F : ℕ → Submodule k B) where
  y : ℕ → B
  w : ℕ → ℕ
  S : Finset ℕ
  ladder : Ladder k (fun n => (F n).toAddSubgroup) y w S
  card : S.powerset.card = finrank k B

/-- Among products of equal length a larger index has higher priority. -/
def fewer (v u : Finset ℕ) : Prop :=
  v.card < u.card ∨ (v.card = u.card ∧ (∑ i ∈ v, 2^i : ℕ) < (∑ i ∈ u, 2^i : ℕ))

namespace Frame

variable (T : Frame F) {u v : Finset ℕ} {i : ℕ}

def deg (u : Finset ℕ) : ℕ := weight T.w u

def term (u : Finset ℕ) : B := mon T.y (order u)

def low (u : Finset ℕ) : Submodule k B :=
  F (T.deg u + 1) ⊔ Submodule.span k
    {b | ∃ v : Finset ℕ, v ⊆ T.S ∧ T.deg v = T.deg u ∧ fewer v u ∧ b = T.term v}

theorem deg_insert (h : i ∉ u) : T.deg (insert i u) = T.w i + T.deg u := by
  simp only [deg, weight, sum_insert h]

theorem fewer_insert (hvu : fewer v u) (hv : i ∉ v) (hu : i ∉ u) :
    fewer (insert i v) (insert i u) := by
  simp only [fewer, card_insert_of_notMem hv, card_insert_of_notMem hu,
    sum_insert hv, sum_insert hu] at *
  omega

theorem term_mem (hf : Ranks.Filtered F) (hu : u ⊆ T.S) :
    T.term u ∈ F (T.deg u) := by
  have h := T.ladder.word (fun a b => hf.mul a b) (by change (1:B) ∈ F 0; rw [hf.whole]; trivial)
    _ (order_allowed _ hu)
  rw [order_weight] at h
  exact h

theorem span_at (n : ℕ) :
    F n ≤ Submodule.span k (Set.range (fun u : {u : ↥T.S.powerset // n ≤ T.deg u.val} =>
      T.term u.val.val)) := by
  intro z hz
  have hh := T.ladder.span n z hz
  apply (show earlier (operations k B T.y) T.w T.S 1 n (T.S.card+1) ≤ _ from ?_) hh
  apply Submodule.span_le.mpr
  rintro _ ⟨u,⟨hu,hd⟩,rfl⟩
  refine Submodule.subset_span ⟨⟨⟨u,mem_powerset.mpr hu⟩,show n ≤ weight T.w u by omega⟩,?_⟩
  exact (op_one k T.y _).symm

theorem total_le [FiniteDimensional k B] (ht : 0 < t) (ht' : t < 1)
    (hf : Ranks.Filtered F) (hm : F m = ⊥) :
    (∏ i ∈ T.S, (1 + t^T.w i)) ≤ Ranks.hilbert F t m := by
  have hh := weighted_count ht ht' hf hm (fun u : ↥T.S.powerset => T.deg u.val)
    (fun u => T.term u.val) ((Fintype.card_coe _).trans T.card) T.span_at
  rw [prod_one_add]
  simp only [prod_pow_eq_pow_sum]
  change (∑ u ∈ T.S.powerset.attach, t^T.deg u.val) ≤ _ at hh
  rwa [sum_attach T.S.powerset (fun u => t^T.deg u)] at hh

theorem earlier_low (hf : Ranks.Filtered F) (u : Finset ℕ) :
    earlier (operations k B T.y) T.w T.S 1 (T.deg u) u.card ≤ T.low u := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,⟨hv,hd⟩,rfl⟩
  change run (operations k B T.y) 1 (order v) ∈ T.low u
  rw [op_one]
  rcases hd with hd | ⟨he,hl⟩
  · exact Submodule.mem_sup_left (hf.anti (Nat.succ_le_of_lt hd) (T.term_mem hf hv))
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨v,hv,he.symm,Or.inl hl,rfl⟩)

/-- Straightening a new left multiplier produces a product with the
enlarged mask, or zero in the repeated case, up to shorter products. -/
theorem straighten (hu : u ⊆ T.S) (hi : i ∈ T.S) :
    T.y i * T.term u - (if i ∈ u then 0 else T.term (insert i u)) ∈
      earlier (operations k B T.y) T.w T.S 1 (T.w i + T.deg u) (u.card+1) := by
  let l := i :: order u
  have ha : allowed T.S l := by
    intro j hj
    exact (List.mem_cons.mp hj).elim (fun e => e.symm ▸ hi) (order_allowed _ hu j)
  have hl : l.length = u.card+1 := by simp only [l,List.length_cons,(order_good u).2.2]
  have he : wt T.w l = T.w i + T.deg u := by simp only [l,wt_cons,order_weight,deg]
  have hx : T.y i * T.term u = run (operations k B T.y) 1 l := by
    rw [op_one]; simp [l,term,mon]
  rw [hx, ← he, ← hl]
  have h := T.ladder.restricted B
  apply h.lower_le
  split
  next hin =>
    rw [sub_zero]
    exact h.repeat_mem ha (by simp [l,List.nodup_cons,order,hin]) 1
  next hout =>
    have hp : l.Perm (order (insert i u)) := by
      apply List.perm_of_nodup_nodup_toFinset_eq _ (order_good _).1
      · simp [l,(order_good u).2.1,(order_good (insert i u)).2.1]
      · simp [l,order,hout]
    rw [term, ← op_one k T.y]
    exact h.perm hp ha 1

theorem multiply_low (hf : Ranks.Filtered F) (hi : i ∈ T.S) (hu : i ∉ u)
    {z : B} (hz : z ∈ T.low u) : T.y i * z ∈ T.low (insert i u) := by
  let φ := byLeft k B B (T.y i)
  suffices T.low u ≤ (T.low (insert i u)).comap φ from this hz
  apply sup_le
  · intro r hr
    change T.y i * r ∈ T.low (insert i u)
    apply Submodule.mem_sup_left
    rw [T.deg_insert hu, Nat.add_assoc]
    exact hf.mul (T.ladder.member i hi) hr
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,hd,hlt,rfl⟩
  change T.y i * T.term v ∈ T.low (insert i u)
  have hl : T.y i * T.term v - (if i ∈ v then 0 else T.term (insert i v)) ∈
      T.low (insert i u) := by
    apply T.earlier_low hf
    rw [T.deg_insert hu, card_insert_of_notMem hu, ← hd]
    have hcard : v.card ≤ u.card := hlt.elim Nat.le_of_lt (fun h => h.1.le)
    apply (show earlier (operations k B T.y) T.w T.S 1 (T.w i + T.deg v) (v.card+1) ≤
        earlier (operations k B T.y) T.w T.S 1 (T.w i + T.deg v) (u.card+1)
        from ?_) (T.straighten hv hi)
    apply Submodule.span_mono
    rintro _ ⟨s,⟨hs,ht⟩,rfl⟩
    exact ⟨s,⟨hs,by omega⟩,rfl⟩
  split at hl
  · simpa only [sub_zero] using hl
  next hv' =>
    have hnew : T.term (insert i v) ∈ T.low (insert i u) := by
      apply Submodule.mem_sup_right
      refine Submodule.subset_span ⟨insert i v,insert_subset hi hv,?_,
        fewer_insert hlt hv' hu,rfl⟩
      rw [T.deg_insert hv', T.deg_insert hu, hd]
    simpa only [sub_add_cancel] using Submodule.add_mem _ hl hnew

theorem multiply_lead (hf : Ranks.Filtered F) (hsub : u ⊆ T.S)
    (hi : i ∈ T.S) (hu : i ∉ u) {z : B} (hz : z - T.term u ∈ T.low u) :
    T.y i * z - T.term (insert i u) ∈ T.low (insert i u) := by
  have h₁ := T.multiply_low hf hi hu hz
  have h₂ : T.y i * T.term u - T.term (insert i u) ∈ T.low (insert i u) := by
    apply T.earlier_low hf
    rw [T.deg_insert hu, card_insert_of_notMem hu]
    simpa only [ite_eq_right hu] using T.straighten hsub hi
  rw [mul_sub] at h₁
  simpa only [sub_add_sub_cancel] using Submodule.add_mem _ h₁ h₂

end Frame
end
end UnitDistance.Ihara.Delays
