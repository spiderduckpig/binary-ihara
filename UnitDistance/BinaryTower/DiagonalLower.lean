module

public import UnitDistance.BinaryTower.DiagonalPair

@[expose] public section

/-! Starting with copies of the induced rows, test them by the dual basis
of the current layer. The tests vanish on every deeper copy as well as
on the part discarded by the total-degree quotient. -/
namespace UnitDistance.BinaryTower.Induce
open GroupAugmentation Module Finset
open TenGrowth (k layer)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

variable {X Y : Type} [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]

theorem by_test (D S T : Submodule k X) (E : X →ₗ[k] Y)
    (hD : D ≤ LinearMap.ker E) (hT : T ≤ S) (hE : T ≤ LinearMap.ker E) :
    finrank k (S.map E) + finrank k (T.map D.mkQ) ≤ finrank k (S.map D.mkQ) := by
  let F := D.liftQ E hD
  have hs := SixGrowth.rank_map (S.map D.mkQ) F
  rw [← Submodule.map_comp,show F.comp D.mkQ = E from Submodule.liftQ_mkQ D E hD] at hs
  have ht : T.map D.mkQ ≤ (S.map D.mkQ) ⊓ LinearMap.ker F := by
    refine le_inf (Submodule.map_mono hT) ?_
    rintro _ ⟨x,hx,rfl⟩
    exact hE hx
  exact (Nat.add_le_add_left (Submodule.finrank_mono ht) _).trans_eq hs

variable {U G : Type} [Group U] [Group G] {d e : ℕ}
    (f : U →* G) {L : Submodule k (Vec d U)}

theorem sampled (hl : Stable L) (i : ℕ) (a : Fin e → A k U) (φ : Fin e → Form U)
    (ha : ∀ r, a r ∈ power k U i) (hφ : ∀ j, power k U (i+1) ≤ LinearMap.ker (φ j))
    (hd : ∀ j r, φ j (a r) = if j = r then 1 else 0)
    (W : Submodule k (Vec d G)) :
    copies e ((extended f L).map W.mkQ) ≤ (slice d G f L i).map (sample φ W) := by
  intro y hy
  have h (r : Fin e) : ∃ z ∈ slice d G f L i, ∀ j, sample φ W z j =
      if j = r then y r else 0 := by
    obtain ⟨v,hv,he⟩ := hy r trivial
    obtain ⟨z,hz,hr⟩ := realize f hl (ha r) hv
    refine ⟨z,⟨hz,?_⟩,?_⟩
    · intro ψ hψ
      rw [hr ψ ((power_succ_le k U i).trans hψ),LinearMap.mem_ker.mp (hψ (ha r)),zero_smul]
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

variable [Fintype U] [Fintype G]

theorem lower_step (hl : Stable L) (n i : ℕ) :
    layer U i * finrank k ((extended f L).map (rows d G (n-i)).mkQ) +
      finrank k ((slice d G f L (i+1)).map (box d U G n).mkQ) ≤
    finrank k ((slice d G f L i).map (box d U G n).mkQ) := by
  obtain ⟨e,a,φ,he,ha,hφ,hd⟩ := pair (U:=U) i
  let W := rows d G (n-i)
  have hb : box d U G n ≤ LinearMap.ker (sample φ W) := by
    intro z hz
    apply LinearMap.mem_ker.mpr
    funext j
    exact (Submodule.Quotient.mk_eq_zero W).mpr (hz i (φ j) (hφ j))
  have ht : slice d G f L (i+1) ≤ LinearMap.ker (sample φ W) := by
    intro z hz
    apply LinearMap.mem_ker.mpr
    funext j
    change W.mkQ (z (φ j)) = 0
    rw [hz.2 _ (hφ j),map_zero]
  rw [← he,← copies_rank]
  exact (Nat.add_le_add_right (Submodule.finrank_mono (sampled f hl i a φ ha hφ hd W)) _).trans
    (by_test _ _ _ _ hb (slice_le f L i) ht)

theorem lower (hl : Stable L) (n M : ℕ) :
    (∑ i ∈ range M, layer U i * finrank k ((extended f L).map (rows d G (n-i)).mkQ)) ≤
      finrank k ((bundle f ⊤ L).map (box d U G n).mkQ) := by
  have h (m : ℕ) : (∑ i ∈ range m,
      layer U i * finrank k ((extended f L).map (rows d G (n-i)).mkQ)) +
      finrank k ((slice d G f L m).map (box d U G n).mkQ) ≤
      finrank k ((bundle f ⊤ L).map (box d U G n).mkQ) := by
    induction m with
    | zero =>
      rw [sum_range_zero,zero_add]
      exact Submodule.finrank_mono (Submodule.map_mono
        (show slice d G f L 0 ≤ bundle f ⊤ L from fun _ hx => hx.1))
    | succ m ih =>
      rw [sum_range_succ,add_assoc]
      exact (Nat.add_le_add_left (lower_step f hl n m) _).trans ih
  exact (Nat.le_add_right _ _).trans (h M)

end
end UnitDistance.BinaryTower.Induce
