module

public import UnitDistance.BinaryTower.Diagonal

@[expose] public section

/-! Bound the dimension after taking the total-degree quotient by first
filtering on the group G. Each copy of a local row pays its original degree. -/
namespace UnitDistance.BinaryTower.Induce
open GroupAugmentation Module Finset
open TenGrowth (k layer)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

variable {X Y : Type} [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]

theorem map_dim (L W : Submodule k X) (T : X →ₗ[k] Y)
    (h : L ⊓ W ≤ LinearMap.ker T) :
    finrank k (L.map T) ≤ finrank k (L.map W.mkQ) := by
  have he := SixGrowth.rank_map L W.mkQ
  rw [Submodule.ker_mkQ] at he
  have ht := SixGrowth.rank_map L T
  have hm := Submodule.finrank_mono (le_inf (inf_le_left : L ⊓ W ≤ L) h)
  linarith! only [he,ht,hm]

theorem sum_dim {e c : ℕ} (S : Fin e → Submodule k X) (h : ∀ j, finrank k (S j) ≤ c) :
    finrank k (⨆ j, S j : Submodule k X) ≤ e*c := by
  have hs (I : Finset (Fin e)) : finrank k (⨆ j ∈ I, S j : Submodule k X) ≤ I.card*c := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih =>
      rw [card_insert_of_notMem hi,add_mul,one_mul,Finset.iSup_insert]
      have he := Submodule.finrank_sup_add_finrank_inf_eq (S i) (⨆ j ∈ I, S j)
      have := h i
      omega
  have hu : (⨆ j, S j) ≤ (⨆ j ∈ univ, S j) := by
    apply iSup_le
    intro j
    exact le_iSup₂_of_le j (mem_univ j) le_rfl
  have hm := hs univ
  rw [card_univ,Fintype.card_fin] at hm
  exact (Submodule.finrank_mono hu).trans hm

variable {U G : Type} [Group U] [Group G] [Fintype U] [Fintype G] {d : ℕ}
    (f : U →* G) (L : Submodule k (Vec d U))

theorem upper_step (n i : ℕ) :
    finrank k ((bundle f (power k G i) L).map (box d U G n).mkQ) ≤
      layer G i * finrank k (L.map (rows d U (n-i)).mkQ) +
      finrank k ((bundle f (power k G (i+1)) L).map (box d U G n).mkQ) := by
  obtain ⟨e,b,he,hb,hc⟩ := TenGrowth.representatives _ _ (power_succ_le k G i)
  let Q := (box d U G n).mkQ
  let J := bundle f (power k G (i+1)) L
  let S := fun j => L.map (Q.comp (twist f d (b j)))
  have hs (j : Fin e) : finrank k (S j) ≤ finrank k (L.map (rows d U (n-i)).mkQ) := by
    apply map_dim
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (total_degree f (hb (Submodule.subset_span ⟨j,rfl⟩)) hx.2)
  have sub : (bundle f (power k G i) L).map Q ≤ (⨆ j, S j) ⊔ J.map Q := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,x,hx,rfl⟩
    obtain ⟨w,hw,u,hu,rfl⟩ := Submodule.mem_sup.mp (hc ha)
    change Q (twist f d (w+u) x) ∈ (⨆ j, S j) ⊔ J.map Q
    rw [map_add,LinearMap.add_apply,map_add]
    refine Submodule.mem_sup.mpr ⟨_,?_,_,⟨_,Submodule.subset_span ⟨u,hu,x,hx,rfl⟩,rfl⟩,rfl⟩
    clear ha
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      exact (le_iSup S j) ⟨x,hx,rfl⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add,LinearMap.add_apply,map_add]
      exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      rw [map_smul,LinearMap.smul_apply,map_smul]
      exact Submodule.smul_mem _ c ha
  rw [show layer G i = e by unfold layer; omega]
  exact (Submodule.finrank_mono sub).trans
    ((Nat.le.intro (Submodule.finrank_sup_add_finrank_inf_eq (⨆ j, S j) (J.map Q))).trans
      (Nat.add_le_add_right (sum_dim S hs) _))

theorem upper (n M : ℕ) (hg : IsPGroup 2 G) (hM : Nat.card G ≤ M) :
    finrank k ((bundle f ⊤ L).map (box d U G n).mkQ) ≤
      ∑ i ∈ range M, layer G i * finrank k (L.map (rows d U (n-i)).mkQ) := by
  have h (m : ℕ) : finrank k ((bundle f ⊤ L).map (box d U G n).mkQ) ≤
      (∑ i ∈ range m, layer G i * finrank k (L.map (rows d U (n-i)).mkQ)) +
      finrank k ((bundle f (power k G m) L).map (box d U G n).mkQ) := by
    induction m with
    | zero => rw [power_zero,sum_range_zero,zero_add]
    | succ m ih =>
      rw [sum_range_succ,add_assoc]
      exact ih.trans (Nat.add_le_add_left (upper_step f L n m) _)
  have hb : bundle f ⊥ L = ⊥ := by
    refine bot_unique (Submodule.span_le.mpr ?_)
    rintro _ ⟨b,hb,x,_,rfl⟩
    change b=0 at hb
    rw [hb,map_zero,LinearMap.zero_apply]
    exact Submodule.zero_mem _
  have ht := h M
  rw [show power k G M = ⊥ from power_eq_bot_of_card_le G 2 hg M hM,hb,Submodule.map_bot,
    finrank_bot,add_zero] at ht
  exact ht

end
end UnitDistance.BinaryTower.Induce
