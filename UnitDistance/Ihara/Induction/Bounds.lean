module

public import UnitDistance.Ihara.Induction.Layers

@[expose] public section

/-!
# Two bounds on the same total-degree quotient

Filter by the local augmentation powers to get the lower bound and by
the filtration on B to get the upper bound. The comparison is valid at
every cutoff n, before any specialization to a Hilbert series. This is
the argument of BinaryTower.DiagonalLower and BinaryTower.DiagonalUpper
with arbitrary coefficient field, target algebra and column type.
-/

namespace UnitDistance.Ihara.Induction
open GroupAugmentation Ranks Module Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {k P B ι : Type} [Field k] [Group P] [Ring B] [Algebra k B]
variable (ρ : A k P →ₐ[k] B) {L : Submodule k (ι → A k P)} {e : ℕ}

def slice (L : Submodule k (ι → A k P))
    (i : ℕ) : Submodule k (Grid k P B ι) where
  carrier := {z | z ∈ bundle ρ ⊤ L ∧ ∀ φ : Form k P, power k P i ≤ LinearMap.ker φ → z φ = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => rfl⟩
  add_mem' hx hy := ⟨Submodule.add_mem _ hx.1 hy.1,fun φ hφ => by
    rw [LinearMap.add_apply,hx.2 φ hφ,hy.2 φ hφ,add_zero]⟩
  smul_mem' c _ hx := ⟨Submodule.smul_mem _ c hx.1,fun φ hφ => by
    rw [LinearMap.smul_apply,hx.2 φ hφ,smul_zero]⟩

theorem slice_le (L : Submodule k (ι → A k P)) (i : ℕ) :
    slice ρ L (i+1) ≤ slice ρ L i :=
  fun _ hz => ⟨hz.1,fun φ hφ => hz.2 φ ((power_succ_le k P i).trans hφ)⟩

def sample (φ : Fin e → Form k P) (W : Submodule k (ι → B)) :
    Grid k P B ι →ₗ[k] (Fin e → (ι → B) ⧸ W) where
  toFun z j := W.mkQ (z (φ j))
  map_add' _ _ := by funext j; exact map_add W.mkQ _ _
  map_smul' _ _ := by funext j; exact map_smul W.mkQ _ _

theorem sampled (hl : LeftStable L) (i : ℕ) (a : Fin e → A k P) (φ : Fin e → Form k P)
    (ha : ∀ r, a r ∈ power k P i) (hφ : ∀ j, power k P (i+1) ≤ LinearMap.ker (φ j))
    (hd : ∀ j r, φ j (a r) = if j = r then 1 else 0)
    (W : Submodule k (ι → B)) :
    copies e ((extended ρ L).map W.mkQ) ≤ (slice ρ L i).map (sample φ W) := by
  intro y hy
  have h (r : Fin e) : ∃ z ∈ slice ρ L i, ∀ j, sample φ W z j =
      if j = r then y r else 0 := by
    obtain ⟨v,hv,he⟩ := hy r trivial
    obtain ⟨z,hz,hr⟩ := realize ρ hl (ha r) hv
    refine ⟨z,⟨hz,?_⟩,?_⟩
    · intro ψ hψ
      rw [hr ψ ((power_succ_le k P i).trans hψ),LinearMap.mem_ker.mp (hψ (ha r)),zero_smul]
    · intro j
      change W.mkQ (z (φ j)) = _
      rw [hr _ (hφ j),hd]
      split
      · rw [one_smul]; exact he
      · rw [zero_smul,map_zero]
  choose z hz hz' using h
  refine ⟨∑ r, z r,Submodule.sum_mem _ (fun r _ => hz r),?_⟩
  funext j
  rw [map_sum,Finset.sum_apply]
  simp only [hz',sum_ite_eq,mem_univ,ite_true]

variable [Finite P] [Finite ι] [FiniteDimensional k B] (F : ℕ → Submodule k B)

theorem lower_step (hl : LeftStable L) (n i : ℕ) :
    layer (power k P) i * finrank k ((extended ρ L).map (W F (n-i)).mkQ) +
      finrank k ((slice ρ L (i+1)).map (box P ι F n).mkQ) ≤
    finrank k ((slice ρ L i).map (box P ι F n).mkQ) := by
  obtain ⟨a,φ,ha,_,hφ,hd⟩ := basis_pair (power k P) i
  let W := Ranks.W F (n-i) (ι:=ι)
  have hb : box P ι F n ≤ LinearMap.ker (sample φ W) := by
    intro z hz
    apply LinearMap.mem_ker.mpr
    funext j
    exact (Submodule.Quotient.mk_eq_zero W).mpr (hz i (φ j) (hφ j))
  have ht : slice ρ L (i+1) ≤ LinearMap.ker (sample φ W) := by
    intro z hz
    apply LinearMap.mem_ker.mpr
    funext j
    change W.mkQ (z (φ j)) = 0
    rw [hz.2 _ (hφ j),map_zero]
  rw [← copies_rank]
  exact (Nat.add_le_add_right (Submodule.finrank_mono (sampled ρ hl i a φ ha hφ hd W)) _).trans
    (by_test _ _ _ _ hb (slice_le ρ L i) ht)

theorem lower (hl : LeftStable L) (n M : ℕ) :
    (∑ i ∈ range M, layer (power k P) i * finrank k ((extended ρ L).map (W F (n-i)).mkQ)) ≤
      finrank k ((bundle ρ ⊤ L).map (box P ι F n).mkQ) := by
  have h (m : ℕ) : (∑ i ∈ range m,
      layer (power k P) i * finrank k ((extended ρ L).map (W F (n-i)).mkQ)) +
      finrank k ((slice ρ L m).map (box P ι F n).mkQ) ≤
      finrank k ((bundle ρ ⊤ L).map (box P ι F n).mkQ) := by
    induction m with
    | zero =>
      rw [sum_range_zero,zero_add]
      exact Submodule.finrank_mono (Submodule.map_mono
        (show slice ρ L 0 ≤ bundle ρ ⊤ L from fun _ hx => hx.1))
    | succ m ih =>
      rw [sum_range_succ,add_assoc]
      exact (Nat.add_le_add_left (lower_step ρ F hl n m) _).trans ih
  exact (Nat.le_add_right _ _).trans (h M)

variable {F} (L : Submodule k (ι → A k P))

theorem upper_step (hF : Filtered F) (hρ : ∀ n, ∀ a ∈ power k P n, ρ a ∈ F n)
    (n i : ℕ) :
    finrank k ((bundle ρ (F i) L).map (box P ι F n).mkQ) ≤
      layer F i * finrank k (L.map (W (power k P) (n-i)).mkQ) +
      finrank k ((bundle ρ (F (i+1)) L).map (box P ι F n).mkQ) := by
  obtain ⟨b,_,hb,hc,_,_⟩ := basis_pair F i
  let Q := (box P ι F n).mkQ
  let J := bundle ρ (F (i+1)) L
  let S := fun j => L.map (Q.comp (twist ρ (b j)))
  have hs (j : Fin (layer F i)) : finrank k (S j) ≤ finrank k (L.map (W (power k P) (n-i)).mkQ) := by
    apply map_dim
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (total_degree ρ hF hρ (hb j) hx.2)
  have sub : (bundle ρ (F i) L).map Q ≤ (⨆ j, S j) ⊔ J.map Q := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,x,hx,rfl⟩
    obtain ⟨w,hw,u,hu,rfl⟩ := Submodule.mem_sup.mp (hc ha)
    change Q (twist ρ (w+u) x) ∈ (⨆ j, S j) ⊔ J.map Q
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
  exact (Submodule.finrank_mono sub).trans
    ((Nat.le.intro (Submodule.finrank_sup_add_finrank_inf_eq (⨆ j, S j) (J.map Q))).trans
      (Nat.add_le_add_right (sum_dim S hs) _))

theorem upper (hF : Filtered F) (hρ : ∀ n, ∀ a ∈ power k P n, ρ a ∈ F n)
    (n M : ℕ) (hM : F M = ⊥) :
    finrank k ((bundle ρ ⊤ L).map (box P ι F n).mkQ) ≤
      ∑ i ∈ range M, layer F i * finrank k (L.map (W (power k P) (n-i)).mkQ) := by
  have h (m : ℕ) : finrank k ((bundle ρ ⊤ L).map (box P ι F n).mkQ) ≤
      (∑ i ∈ range m, layer F i * finrank k (L.map (W (power k P) (n-i)).mkQ)) +
      finrank k ((bundle ρ (F m) L).map (box P ι F n).mkQ) := by
    induction m with
    | zero => rw [hF.whole,sum_range_zero,zero_add]
    | succ m ih =>
      rw [sum_range_succ,add_assoc]
      exact ih.trans (Nat.add_le_add_left (upper_step ρ L hF hρ n m) _)
  have hb : bundle ρ ⊥ L = ⊥ := by
    refine bot_unique (Submodule.span_le.mpr ?_)
    rintro _ ⟨b,hb,x,_,rfl⟩
    change b=0 at hb
    rw [hb,map_zero,LinearMap.zero_apply]
    exact Submodule.zero_mem _
  have ht := h M
  rw [hM,hb,Submodule.map_bot,
    finrank_bot,add_zero] at ht
  exact ht

end
end UnitDistance.Ihara.Induction
