module

public import UnitDistance.Ihara.Induction.Lift

@[expose] public section

/-!
# Counting ranks one layer at a time

A single choice of representatives and dual forms works for both estimates.
For the lower estimate the map E tests the current layer and kills the next
one. For the upper estimate we cover the current layer by a sum of images.
-/

namespace UnitDistance.Ihara.Induction
open GroupAugmentation Ranks Module Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {k X Y : Type} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y]

/-- Dimension of the image of filtration level i modulo the next. -/
def layer (F : ℕ → Submodule k X) (i : ℕ) : ℕ :=
  finrank k ((F i).map (F (i+1)).mkQ)

variable [FiniteDimensional k X]

theorem basis_pair (F : ℕ → Submodule k X) (i : ℕ) :
    ∃ (a : Fin (layer F i) → X) (φ : Fin (layer F i) → X →ₗ[k] k),
      (∀ r, a r ∈ F i) ∧ F i ≤ Submodule.span k (Set.range a) ⊔ F (i+1) ∧
      (∀ j, F (i+1) ≤ LinearMap.ker (φ j)) ∧
      ∀ j r, φ j (a r) = if j = r then 1 else 0 := by
  let V := F (i+1)
  let T := (F i).map V.mkQ
  let b : Basis (Fin (layer F i)) k T := Module.finBasis k T
  have h (j : Fin (layer F i)) : ∃ a ∈ F i, V.mkQ a = T.subtype (b j) := (b j).property
  choose a ha ha' using h
  choose ψ hψ using (fun j : Fin (layer F i) => LinearMap.exists_extend (b.coord j))
  refine ⟨a,fun j => (ψ j).comp V.mkQ,ha,?_,?_,?_⟩
  · have he : T = (Submodule.span k (Set.range a)).map V.mkQ := by
      rw [← Submodule.span_image,← Set.range_comp,
        show V.mkQ ∘ a = T.subtype ∘ b from funext ha',Set.range_comp,
        Submodule.span_image,b.span_eq,Submodule.map_subtype_top]
    have hle := Submodule.map_le_iff_le_comap.mp he.le
    rw [Submodule.comap_map_eq,Submodule.ker_mkQ] at hle
    exact hle
  · intro j x hx
    change ψ j (V.mkQ x) = 0
    rw [show V.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx,map_zero]
  · intro j r
    change ψ j (V.mkQ (a r)) = _
    rw [ha',← LinearMap.comp_apply,hψ,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
    simp [eq_comm]

theorem rank_map (U : Submodule k X) (f : X →ₗ[k] Y) :
    finrank k (U.map f) + finrank k (U ⊓ LinearMap.ker f : Submodule k X) =
      finrank k U := by
  have h := dim_map f U
  unfold dim at h
  exact_mod_cast h

theorem map_dim (L W : Submodule k X) (T : X →ₗ[k] Y)
    (h : L ⊓ W ≤ LinearMap.ker T) :
    finrank k (L.map T) ≤ finrank k (L.map W.mkQ) := by
  have he := rank_map L W.mkQ
  rw [Submodule.ker_mkQ] at he
  have ht := rank_map L T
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

theorem by_test (D S T : Submodule k X) (E : X →ₗ[k] Y)
    (hD : D ≤ LinearMap.ker E) (hT : T ≤ S) (hE : T ≤ LinearMap.ker E) :
    finrank k (S.map E) + finrank k (T.map D.mkQ) ≤ finrank k (S.map D.mkQ) := by
  let F := D.liftQ E hD
  have hs := rank_map (S.map D.mkQ) F
  rw [← Submodule.map_comp,show F.comp D.mkQ = E from Submodule.liftQ_mkQ D E hD] at hs
  have ht : T.map D.mkQ ≤ (S.map D.mkQ) ⊓ LinearMap.ker F := by
    refine le_inf (Submodule.map_mono hT) ?_
    rintro _ ⟨x,hx,rfl⟩
    exact hE hx
  exact (Nat.add_le_add_left (Submodule.finrank_mono ht) _).trans_eq hs

def copies (e : ℕ) (S : Submodule k X) :=
  Submodule.pi (Set.univ : Set (Fin e)) (fun _ => S)

def unpack (e : ℕ) (S : Submodule k X) :
    copies e S ≃ₗ[k] (Fin e → S) where
  toFun a i := ⟨a.val i,a.property i trivial⟩
  invFun v := ⟨fun i => v i,fun i _ => (v i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem copies_rank (e : ℕ) (S : Submodule k X) :
    finrank k (copies e S) = e*finrank k S := by
  rw [(unpack e S).finrank_eq,finrank_pi_fintype]
  simp

end
end UnitDistance.Ihara.Induction
