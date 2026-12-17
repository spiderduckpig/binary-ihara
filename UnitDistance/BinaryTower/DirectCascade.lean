module

public import UnitDistance.BinaryTower.Propagation
public import UnitDistance.BinaryTower.DirectSavings

@[expose] public section

/-! Use a different ordered family of operators at each coordinate.
Only its effect on the chosen mask and on the preceding span is needed.
This permits an independent change of PBW basis for each rotation. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Bill Filtered
noncomputable section

variable {J S : Finset ℕ}
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {a w : ℕ → ℕ} {W : ℕ → Submodule K V} {v : Col J S → V}

structure Cascade (a w : ℕ → ℕ) (W : ℕ → Submodule K V) (v : Col J S → V) where
  op : Col J S → ℕ → V →ₗ[K] V
  respects : ∀ c k, k ∈ S → ∀ n, W n ≤ (W (n + w k)).comap (op c k)
  triangular : ∀ c k, k ∈ S → earlierSpan (K := K) a w v (orderKey a w c) ≤
    (earlierSpan a w v ((orderKey a w c).add w k)).comap (op c k)
  straight : ∀ c k (hk : k ∈ S), k ∉ c.2.val → op c k (v c) - v (grow c k hk) ∈
    earlierSpan (K := K) a w v ((orderKey a w c).add w k)

theorem Cascade.one_more (A : Cascade a w W v) {c : Col J S} {r k : ℕ}
    (h : Raised a w W v c r) (hk : k ∈ S) (hm : k ∉ c.2.val) :
    Raised a w W v (grow c k hk) r := by
  let E := earlierSpan (K := K) a w v ((orderKey a w c).add w k)
  let U := W (shift a w c + r + w k) ⊔ E
  have ht : A.op c k (v c) ∈ U := by
    have h₁ : W (shift a w c + r) ≤ U.comap (A.op c k) :=
      (A.respects c k hk _).trans (Submodule.comap_mono le_sup_left)
    have h₂ : earlierSpan a w v (orderKey a w c) ≤ U.comap (A.op c k) :=
      (A.triangular c k hk).trans (Submodule.comap_mono le_sup_right)
    exact (show v c ∈ U.comap (A.op c k) from (sup_le h₁ h₂) h)
  have hc : A.op c k (v c) - v (grow c k hk) ∈ U := by
    apply (show E ≤ U from le_sup_right)
    exact A.straight c k hk hm
  have hg : shift a w (grow c k hk) + r = shift a w c + r + w k := by
    simp only [shift,grow,weight,Finset.sum_insert hm]
    omega
  unfold Raised
  rw [hg,key_grow _ _ _ _ _ hm]
  simpa only [sub_sub_cancel] using U.sub_mem ht hc

theorem Cascade.superset (A : Cascade a w W v) {c d : Col J S} {r : ℕ}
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

theorem Cascade.propagates (A : Cascade a w W v) {L : List Row} (h : Seeds L a w W v) :
    Propagates L a w W v (prior a w) := by
  rintro c x hx hi ⟨m,hm,he⟩
  obtain ⟨b,hb,hu,hr⟩ := h x hx m hm
  apply A.superset (d := c) hr (Subtype.ext (hb.trans hi))
  rw [hu]
  exact fun i hh => he i (List.mem_toFinset.mp hh)

theorem Cascade.discount {P : Plan} (A : Cascade a w W v) {N : ℕ} {L : List Row}
    (h : valid P L N J S a w) (hw : Antitone W)
    (h0 : ∀ c, v c ∈ W (shift a w c)) (hs : Seeds L a w W v) (M : ℕ) :
    Filtered.mass P.t M (visible W v) ≤ ((∑ i ∈ J, P.t^(a i))-P.saving L)*total P w S := by
  have hbase : Raises W v (prior a w) (shift a w) := by
    intro c
    exact Submodule.mem_sup_left (h0 c)
  exact discounted h hw (prior_wf a w) hbase (A.propagates hs) M

end

end UnitDistance.BinaryTower.DirectGrowth
