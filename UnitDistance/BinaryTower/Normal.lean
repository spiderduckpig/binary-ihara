module

public import UnitDistance.BinaryTower.Straight

@[expose] public section

/-! Square-free spanning and the triangular action needed for propagation. -/
namespace UnitDistance.BinaryTower.Bill.PBW
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open Finset

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (X : ℕ → V →ₗ[K] V) (w : ℕ → ℕ) (S : Finset ℕ)

def order (u : Finset ℕ) := u.sort (· ≥ ·)

theorem order_good (u : Finset ℕ) :
    (order u).Nodup ∧ (order u).toFinset = u ∧ (order u).length = u.card := by
  simp [order]

theorem order_weight (u : Finset ℕ) : wt w (order u) = weight w u := by
  obtain ⟨hd,he,_⟩ := order_good u
  unfold weight wt
  conv => rhs; rw [← he,List.sum_toFinset _ hd]

theorem order_allowed {u : Finset ℕ} (hu : u ⊆ S) : allowed S (order u) := by
  intro i hi
  exact hu (by simpa only [(order_good u).2.1] using List.mem_toFinset.mpr hi)

def earlier (r : V) (d n : ℕ) :=
  Submodule.span K ((fun u => run X r (order u)) '' {u : Finset ℕ | u ⊆ S ∧
    (d < weight w u ∨ d = weight w u ∧ u.card < n)})

variable {X w S} {r : V} {d n : ℕ}

theorem Restricted.lower_le (h : Restricted X w S) :
    lower X w S r d n ≤ earlier X w S r d n := by
  obtain ⟨D,hD⟩ := h.stop
  apply Submodule.span_le.mpr
  rintro _ ⟨l,⟨ha,hh⟩,rfl⟩
  change run X r l ∈ earlier X w S r d n
  generalize hk : D - wt w l = k
  induction k using Nat.strong_induction_on generalizing l with
  | h k outer =>
    by_cases hz : D ≤ wt w l
    · rw [hD _ ha hz]
      exact zero_mem _
    generalize hl : l.length = m
    induction m using Nat.strong_induction_on generalizing l with
    | h m inner =>
      have hle : lower X w S r (wt w l) l.length ≤ earlier X w S r d n := by
        apply Submodule.span_le.mpr
        rintro _ ⟨l',⟨ha',ht⟩,rfl⟩
        have hh' : d < wt w l' ∨ d = wt w l' ∧ l'.length < n := by omega
        by_cases hlt : wt w l < wt w l'
        · exact outer (D-wt w l') (by omega) l' ha' hh' rfl
        · exact inner l'.length (by omega) l' ha' hh' (by omega) (by omega) rfl
      by_cases hnodup : l.Nodup
      · have hperm : l.Perm (order l.toFinset) :=
          List.perm_of_nodup_nodup_toFinset_eq hnodup (order_good _).1 (order_good _).2.1.symm
        have hm : run X r (order l.toFinset) ∈ earlier X w S r d n := by
          apply Submodule.subset_span
          refine ⟨l.toFinset,⟨fun i hi => ha i (List.mem_toFinset.mp hi),?_⟩,rfl⟩
          rw [← order_weight,← perm_wt hperm,List.toFinset_card_of_nodup hnodup]
          exact hh
        simpa only [sub_add_cancel] using Submodule.add_mem _ (hle (h.perm hperm ha r)) hm
      · exact hle (h.repeat_mem ha hnodup r)

variable {J : Finset ℕ}
def columns (X : ℕ → V →ₗ[K] V) (b : ℕ → V) (c : Col J S) :=
  run X (b c.1) (order c.2.val)

theorem earlier_le {a : ℕ → ℕ} {b : ℕ → V} {i : ℕ} (hi : i ∈ S) (c : Col J S) :
    earlier X w S (b c.1) (w i+weight w c.2.val) (c.2.val.card+1) ≤
    earlierSpan (J := J) (S := S) (K := K) a w (columns X b) ((orderKey a w c).add w i) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,⟨hu,he⟩,rfl⟩
  apply Submodule.subset_span
  let z : Col J S := (c.1,⟨u,mem_powerset.mpr hu⟩)
  refine ⟨z,?_,rfl⟩
  change (orderKey a w z).lt ((orderKey a w c).add w i)
  rcases he with hlt | ⟨heq,hc⟩
  · exact Or.inl (show a c.1 + weight w c.2.val + w i < a c.1 + weight w u by omega)
  · exact Or.inr ⟨show a c.1 + weight w u = a c.1 + weight w c.2.val + w i by omega,
      Or.inr ⟨rfl,Or.inl hc⟩⟩

theorem Restricted.straighten (h : Restricted X w S) (a : ℕ → ℕ) (b : ℕ → V)
    (i : ℕ) (hi : i ∈ S) (c : Col J S) :
    X i (columns X b c) - (if i ∈ c.2.val then 0 else columns X b (grow c i hi)) ∈
      earlierSpan (J := J) (S := S) (K := K) a w (columns X b) ((orderKey a w c).add w i) := by
  let l := i :: order c.2.val
  have ha : allowed S l := by
    simp only [l,allowed,List.mem_cons]
    intro j hj
    exact hj.elim (fun he => he.symm ▸ hi) (order_allowed S (mem_powerset.mp c.2.property) j)
  have hh : lower X w S (b c.1) (wt w l) l.length ≤
      earlierSpan (J := J) (S := S) (K := K) a w (columns X b) ((orderKey a w c).add w i) := by
    apply h.lower_le.trans
    rw [show wt w l = w i+weight w c.2.val by simp only [l,wt_cons,order_weight],
      show l.length = c.2.val.card+1 by simp [l,(order_good c.2.val).2.2]]
    exact earlier_le hi c
  apply hh
  split
  next hin =>
    rw [sub_zero]
    exact h.repeat_mem ha (by simp [l,List.nodup_cons,order,hin]) (b c.1)
  next hout =>
    have hp : l.Perm (order (insert i c.2.val)) := by
      apply List.perm_of_nodup_nodup_toFinset_eq _ (order_good _).1
      · simp [l,(order_good c.2.val).2.1,(order_good (insert i c.2.val)).2.1]
      · simp [l,order,hout]
    exact h.perm hp ha (b c.1)

def Restricted.action (h : Restricted X w S) (a : ℕ → ℕ) (b : ℕ → V)
    (W : ℕ → Submodule K V)
    (hw : ∀ k ∈ S, ∀ n, W n ≤ (W (n + w k)).comap (X k)) :
    Action (J := J) (S := S) a w W (columns X b) :=
  ⟨X,hw,h.straighten a b⟩

end
end UnitDistance.BinaryTower.Bill.PBW
