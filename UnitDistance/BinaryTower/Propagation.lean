module

public import UnitDistance.BinaryTower.Site
public import Mathlib.Order.WellFoundedSet

@[expose] public section

/-!
# Extending a certified leading mask

A triangular action on the source sends a square-free product to the
enlarged product plus earlier terms when the new variable is missing.
When it is present only earlier terms are allowed. Under exactly these
straightening and filtration hypotheses we propagate a lift to every
superset and apply the projected-rank bound.
-/

namespace UnitDistance.BinaryTower.Bill
open Filtered Masks
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

structure Key where
  filtration : ℕ
  slot : ℕ
  factors : ℕ
  bits : ℕ

def Key.lt (x y : Key) : Prop :=
  x.filtration > y.filtration ∨ x.filtration = y.filtration ∧
  (x.slot < y.slot ∨ x.slot = y.slot ∧
    (x.factors < y.factors ∨ x.factors = y.factors ∧ x.bits < y.bits))

theorem Key.lt_irrefl (x : Key) : ¬ x.lt x := by unfold lt; omega
theorem Key.lt_trans {x y z : Key} (h : x.lt y) (g : y.lt z) : x.lt z := by
  unfold lt at *
  omega

def Key.add (x : Key) (w : ℕ → ℕ) (k : ℕ) : Key :=
  ⟨x.filtration + w k,x.slot,x.factors+1,x.bits+2^k⟩

theorem Key.add_lt (w : ℕ → ℕ) (k : ℕ) {x y : Key} (h : x.lt y) :
    (x.add w k).lt (y.add w k) := by
  unfold lt at *
  simp only [add]
  omega

variable {J S : Finset ℕ}
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def orderKey (a w : ℕ → ℕ) (c : Col J S) : Key :=
  ⟨shift a w c,c.1,c.2.val.card,∑ i ∈ c.2.val, 2^i⟩

def prior (a w : ℕ → ℕ) (c d : Col J S) := (orderKey a w c).lt (orderKey a w d)

theorem prior_wf (a w : ℕ → ℕ) : WellFounded (prior (J := J) (S := S) a w) := by
  let _ : IsStrictOrder (Col J S) (prior a w) :=
    { irrefl := fun _ => Key.lt_irrefl _
      trans := fun _ _ _ => Key.lt_trans }
  exact Set.wellFoundedOn_univ.mp (Set.finite_univ.wellFoundedOn)

def grow (c : Col J S) (k : ℕ) (hk : k ∈ S) : Col J S :=
  (c.1,⟨insert k c.2.val,Finset.mem_powerset.mpr
    (Finset.insert_subset hk (Finset.mem_powerset.mp c.2.property))⟩)

theorem key_grow (a w : ℕ → ℕ) (c : Col J S) (k : ℕ) (hk : k ∈ S) (hm : k ∉ c.2.val) :
    orderKey a w (grow c k hk) = (orderKey a w c).add w k := by
  simp only [orderKey,shift,weight,grow,Key.add, Finset.sum_insert hm,
    Finset.card_insert_of_notMem hm]
  congr 1 <;> omega

def earlierSpan (a w : ℕ → ℕ) (v : Col J S → V) (x : Key) : Submodule K V :=
  Submodule.span K (v '' {j | (orderKey a w j).lt x})

theorem earlier_mono (a w : ℕ → ℕ) (v : Col J S → V) {x y : Key} (h : x.lt y) :
    earlierSpan (K := K) a w v x ≤ earlierSpan a w v y := by
  apply Submodule.span_mono
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨j,Key.lt_trans hj h,rfl⟩

def Raised (a w : ℕ → ℕ) (W : ℕ → Submodule K V) (v : Col J S → V)
    (c : Col J S) (r : ℕ) : Prop :=
  v c ∈ W (shift a w c + r) ⊔ earlierSpan a w v (orderKey a w c)

structure Action (a w : ℕ → ℕ) (W : ℕ → Submodule K V) (v : Col J S → V) where
  op : ℕ → V →ₗ[K] V
  respects : ∀ k ∈ S, ∀ n, W n ≤ (W (n + w k)).comap (op k)
  straight : ∀ k (hk : k ∈ S) (c : Col J S),
    op k (v c) - (if k ∈ c.2.val then 0 else v (grow c k hk)) ∈
      earlierSpan (K := K) a w v ((orderKey a w c).add w k)

variable {a w : ℕ → ℕ} {W : ℕ → Submodule K V} {v : Col J S → V}

theorem Action.triangular (A : Action a w W v) (k : ℕ) (hk : k ∈ S) (x : Key) :
    earlierSpan (K := K) a w v x ≤ (earlierSpan a w v (x.add w k)).comap (A.op k) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  change A.op k (v j) ∈ earlierSpan (K := K) a w v (x.add w k)
  have he := Key.add_lt w k (show (orderKey a w j).lt x from hj)
  have hp := earlier_mono (K := K) a w v he (A.straight k hk j)
  split at hp
  · simpa only [sub_zero] using hp
  next hn =>
    have hq : v (grow j k hk) ∈ earlierSpan (K := K) a w v (x.add w k) := by
      apply Submodule.subset_span
      exact ⟨grow j k hk,show (orderKey a w (grow j k hk)).lt (x.add w k) by
        rw [key_grow _ _ _ _ _ hn]; exact he,rfl⟩
    simpa only [sub_add_cancel] using Submodule.add_mem _ hp hq

theorem Action.one_more (A : Action a w W v) {c : Col J S} {r k : ℕ}
    (h : Raised a w W v c r) (hk : k ∈ S) (hm : k ∉ c.2.val) :
    Raised a w W v (grow c k hk) r := by
  let E := earlierSpan (K := K) a w v ((orderKey a w c).add w k)
  let U := W (shift a w c + r + w k) ⊔ E
  have ht : A.op k (v c) ∈ U := by
    have h₁ : W (shift a w c + r) ≤ U.comap (A.op k) :=
      (A.respects k hk _).trans (Submodule.comap_mono le_sup_left)
    have h₂ : earlierSpan a w v (orderKey a w c) ≤ U.comap (A.op k) :=
      (A.triangular k hk _).trans (Submodule.comap_mono le_sup_right)
    exact (show v c ∈ U.comap (A.op k) from (sup_le h₁ h₂) h)
  have hc : A.op k (v c) - v (grow c k hk) ∈ U := by
    apply (show E ≤ U from le_sup_right)
    simpa only [ite_eq_right hm] using A.straight k hk c
  have hg : shift a w (grow c k hk) + r = shift a w c + r + w k := by
    simp only [shift,grow,weight,Finset.sum_insert hm]
    omega
  unfold Raised
  rw [hg,key_grow _ _ _ _ _ hm]
  simpa only [sub_sub_cancel] using U.sub_mem ht hc

theorem Action.superset (A : Action a w W v) {c d : Col J S} {r : ℕ}
    (h : Raised a w W v c r) (hi : c.1 = d.1) (hu : c.2.val ⊆ d.2.val) :
    Raised a w W v d r := by
  suffices hx : ∀ u : Finset ℕ, ∀ hs : c.2.val ∪ u ⊆ S,
      Raised a w W v (c.1, ⟨c.2.val ∪ u, Finset.mem_powerset.mpr hs⟩) r by
    have ht := Finset.mem_powerset.mp d.2.property
    have he := Finset.union_eq_right.mpr hu
    have hv := hx d.2.val (by rw [he]; exact ht)
    have hpair : (c.1, (⟨c.2.val ∪ d.2.val, Finset.mem_powerset.mpr
        (by rw [he]; exact ht)⟩ : ↥S.powerset)) = d := Prod.ext hi (Subtype.ext he)
    rw [hpair] at hv
    exact hv
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro hs
    have he : (c.1, (⟨c.2.val ∪ ∅,Finset.mem_powerset.mpr hs⟩ : ↥S.powerset)) = c :=
      Prod.ext rfl (Subtype.ext (Finset.union_empty _))
    rw [he]
    exact h
  | @insert k u hk ih =>
    intro hs
    have hsub : c.2.val ∪ u ⊆ S := by
      intro x hx
      apply hs
      simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
      tauto
    let b : Col J S := (c.1,⟨c.2.val ∪ u,Finset.mem_powerset.mpr hsub⟩)
    have h₀ : Raised a w W v b r := ih hsub
    have hks : k ∈ S := hs (by simp)
    have he : (c.1, (⟨c.2.val ∪ insert k u,Finset.mem_powerset.mpr hs⟩ : ↥S.powerset)) =
        grow b k hks := Prod.ext rfl (Subtype.ext (by simp [grow,b,Finset.union_insert]))
    rw [he]
    by_cases hm : k ∈ b.2.val
    · rw [show grow b k hks = b from Prod.ext rfl (Subtype.ext (Finset.insert_eq_of_mem hm))]
      exact h₀
    exact A.one_more h₀ hks hm

/-- For each minimal mask we only ask for a lift at the specified
filtration. The verified lifts may be unrelated across depths. -/
def Seeds (L : List Row) (a w : ℕ → ℕ) (W : ℕ → Submodule K V) (v : Col J S → V) :=
  ∀ x ∈ L, ∀ m ∈ x.2.2.2, ∃ c : Col J S,
    c.1.val = x.1 ∧ c.2.val = m.toFinset ∧ Raised a w W v c x.2.1

theorem Action.propagates (A : Action a w W v) {L : List Row} (h : Seeds L a w W v) :
    Propagates L a w W v (prior a w) := by
  rintro c x hx hi ⟨m,hm,he⟩
  obtain ⟨b,hb,hu,hr⟩ := h x hx m hm
  apply A.superset (d := c) hr (Subtype.ext (hb.trans hi))
  rw [hu]
  exact fun i hh => he i (List.mem_toFinset.mp hh)

theorem Action.site_le {P : Plan} (A : Action a w W v) {C : Cut} {N : ℕ} {L : List Row}
    (h : valid P L N J S a w) (hw : Antitone W)
    (h0 : ∀ c, v c ∈ W (shift a w c)) (hs : Seeds L a w W v)
    (hn : ∑ i ∈ J, P.t^(a i) ≤ 6*(P.t^2+C.total P.t)) (M : ℕ) :
    Filtered.mass P.t M (visible W v) ≤ P.price C L * total P w S := by
  have hbase : Raises W v (prior a w) (shift a w) := by
    intro c
    exact Submodule.mem_sup_left (h0 c)
  exact site h hw (prior_wf a w) hbase (A.propagates hs) hn M

end
end UnitDistance.BinaryTower.Bill
