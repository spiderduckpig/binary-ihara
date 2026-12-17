module

public import UnitDistance.BinaryTower.DirectCascade
public import UnitDistance.BinaryTower.HighLetters

@[expose] public section

/-! A separate ordered basis for each coordinate. Multiplication in a
different coordinate need only preserve weight, with no condition on
that basis's ordering. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Bill Bill.PBW Finset
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {a w : ℕ → ℕ} {J S : Finset ℕ} {G : ℕ → Submodule K V}
variable {X : ℕ → ℕ → V →ₗ[K] V} {b : ℕ → V}

def vectors (X : ℕ → ℕ → V →ₗ[K] V) (b : ℕ → V) (c : Col J S) :=
  run (X c.1) (b c.1) (order c.2.val)

theorem earlier_grow {a : ℕ → ℕ} {b : ℕ → V} {i : ℕ} (hi : i ∈ S) (c : Col J S) :
    earlier (X c.1) w S (b c.1) (w i+weight w c.2.val) (c.2.val.card+1) ≤
    earlierSpan (J := J) (S := S) (K := K) a w (vectors X b) ((orderKey a w c).add w i) := by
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

theorem own (h : ∀ j ∈ J, Restricted (X j) w S) (a : ℕ → ℕ) (b : ℕ → V)
    (i : ℕ) (hi : i ∈ S) (c : Col J S) :
    X c.1 i (vectors X b c) - (if i ∈ c.2.val then 0 else vectors X b (grow c i hi)) ∈
      earlierSpan (J := J) (S := S) (K := K) a w (vectors X b) ((orderKey a w c).add w i) := by
  have hs := h _ c.1.property
  let l := i :: order c.2.val
  have ha : allowed S l := by
    simp only [l,allowed,List.mem_cons]
    intro j hj
    exact hj.elim (fun he => he.symm ▸ hi) (order_allowed S (mem_powerset.mp c.2.property) j)
  have hh : lower (X c.1) w S (b c.1) (wt w l) l.length ≤
      earlierSpan (J := J) (S := S) (K := K) a w (vectors X b) ((orderKey a w c).add w i) := by
    apply hs.lower_le.trans
    rw [show wt w l = w i+weight w c.2.val by simp only [l,wt_cons,order_weight],
      show l.length = c.2.val.card+1 by simp [l,(order_good c.2.val).2.2]]
    exact earlier_grow hi c
  apply hh
  split
  next hin =>
    rw [sub_zero]
    exact hs.repeat_mem ha (by simp [l,List.nodup_cons,order,hin]) (b c.1)
  next hout =>
    have hp : l.Perm (order (insert i c.2.val)) := by
      apply List.perm_of_nodup_nodup_toFinset_eq _ (order_good _).1
      · simp [l,(order_good c.2.val).2.1,(order_good (insert i c.2.val)).2.1]
      · simp [l,order,hout]
    exact hs.perm hp ha (b c.1)


theorem earlier_slot {j : ℕ} (hj : j ∈ J) (n : ℕ) {t : Key}
    (he : t.filtration < n+a j ∨ t.filtration = n+a j ∧ j < t.slot) :
    earlier (X j) w S (b j) n (S.card+1) ≤
      earlierSpan (J:=J) (S:=S) (K:=K) a w (vectors X b) t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,⟨hu,hh⟩,rfl⟩
  apply Submodule.subset_span
  let z : Col J S := (⟨j,hj⟩,⟨u,mem_powerset.mpr hu⟩)
  refine ⟨z,show (orderKey a w z).lt t from ?_,rfl⟩
  by_cases hx : t.filtration < a j+weight w u
  · exact .inl hx
  exact .inr ⟨show a j+weight w u=t.filtration by omega,.inl (show j < t.slot by omega)⟩

def Transfers (X : ℕ → ℕ → V →ₗ[K] V) (w : ℕ → ℕ) (J S : Finset ℕ) (b : ℕ → V) :=
  ∀ j ∈ J, ∀ i ∈ S, ∀ c : Col J S,
    X j i (vectors X b c) ∈ earlier (X c.1) w S (b c.1) (weight w c.2.val+w i) (S.card+1)

theorem prior_action (h : ∀ j ∈ J, Restricted (X j) w S) (hX : Transfers X w J S b)
    (d : Col J S) (i : ℕ) (hi : i ∈ S) :
    earlierSpan (J:=J) (S:=S) (K:=K) a w (vectors X b) (orderKey a w d) ≤
    (earlierSpan (J:=J) (S:=S) a w (vectors X b) ((orderKey a w d).add w i)).comap (X d.1 i) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨c,hc,rfl⟩
  change (orderKey a w c).lt (orderKey a w d) at hc
  change X d.1 i (vectors X b c) ∈ earlierSpan (J:=J) (S:=S) (K:=K) a w (vectors X b) ((orderKey a w d).add w i)
  by_cases hs : c.1.val = d.1.val
  · rw [← hs]
    have hl := Key.add_lt w i hc
    have hp := earlier_mono (K:=K) a w (vectors X b) hl (own h a b i hi c)
    split at hp
    · simpa only [sub_zero] using hp
    next hn =>
      have hq : vectors X b (grow c i hi) ∈
          earlierSpan (J:=J) (S:=S) (K:=K) a w (vectors X b) ((orderKey a w d).add w i) := by
        apply Submodule.subset_span
        refine ⟨grow c i hi,show (orderKey a w (grow c i hi)).lt _ from ?_,rfl⟩
        rw [key_grow _ _ _ _ _ hn]; exact hl
      simpa only [sub_add_cancel] using Submodule.add_mem _ hp hq
  · apply earlier_slot c.1.property _ _ (hX _ d.1.property _ hi c)
    simp only [Key.lt,orderKey,shift,Key.add] at hc ⊢
    omega

def axes (h : ∀ j ∈ J, Restricted (X j) w S) (hX : Transfers X w J S b)
    (hw : ∀ j ∈ J, ∀ i ∈ S, ∀ n, G n ≤ (G (n+w i)).comap (X j i)) :
    Cascade (J:=J) (S:=S) a w G (vectors X b) :=
  ⟨fun c => X c.1,fun c => hw _ c.1.property,prior_action h hX,
    fun c i hi hn => by simpa only [ite_eq_right hn] using own h a b i hi c⟩

end

end UnitDistance.BinaryTower.DirectGrowth
