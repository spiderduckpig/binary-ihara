module

public import UnitDistance.BinaryTower.DirectExtendField
public import UnitDistance.GroupAugmentationLayerRanks
public import UnitDistance.BinaryTower.Canonical

@[expose] public section

/-! Graded directions over the actual coefficient field. This isolates
the dimension subgroup argument of DirectPrimitive, DirectPrimitiveSquare
and DirectPrimitiveRank from the old fixed list of Taylor equations. -/

namespace UnitDistance.Ihara.Symbols
open UnitDistance.BinaryTower GroupAugmentation
open DirectGrowth DirectGrowth.BasisChange
open TenGrowth (k)
open Module ExtendField
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
noncomputable section

variable {K G : Type} [Field K] [Group G] [Algebra k K]
    {m n : ℕ} {x y : A K G}

def atoms (K G : Type) [Field K] [Group G] (n : ℕ) : Set (A K G) :=
  ((fun g => delta K g-1) '' (dimensionSubgroup k G n : Set G)) ∪
    (power K G (n+1) : Set (A K G))

def primitive (K G : Type) [Field K] [Group G] (n : ℕ) :=
  Submodule.span K (atoms K G n)

omit [Algebra k K] in
theorem deep : power K G (n+1) ≤ primitive K G n :=
  fun _ h => Submodule.subset_span (Or.inr h)

omit [Algebra k K] in
theorem atom {g : G} (hg : g ∈ dimensionSubgroup k G n) : delta K g-1 ∈ primitive K G n :=
  Submodule.subset_span (Or.inl ⟨g,hg,rfl⟩)

theorem source {g : G} (hg : g ∈ dimensionSubgroup k G n) : delta K g-1 ∈ power K G n := by
  have h : ExtendField.includeK K G (delta k g-1) ∈ power K G n :=
    ExtendField.lift_mem hg
  rwa [map_sub,ExtendField.delta_map,map_one] at h

theorem below : primitive K G n ≤ power K G n := by
  apply Submodule.span_le.mpr
  rintro _ (⟨g,hg,rfl⟩|hh)
  · exact source hg
  exact power_succ_le K G n hh

omit [Algebra k K] in
theorem aug_diff (g : G) : delta K g-1 ∈ power K G 1 := by
  rw [power_one,LinearMap.mem_ker]
  simp

omit [Algebra k K] in
theorem tangent : power K G 1 ≤ primitive K G 1 := by
  have f (z : A K G) : z-augmentation K G z • 1 ∈ primitive K G 1 := by
    induction z using MonoidAlgebra.induction_on with
    | of g =>
      change delta K g - augmentation K G (delta K g) • 1 ∈ _
      rw [augmentation_delta,one_smul]
      exact atom (aug_diff (K:=k) g)
    | add x y hx hy =>
      rw [map_add,add_smul,add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | smul r x hx =>
      rw [map_smul,smul_assoc,← smul_sub]
      exact Submodule.smul_mem _ _ hx
  intro z hz
  rw [power_one] at hz
  have hh : augmentation K G z = 0 := hz
  simpa [hh] using f z

theorem bracket_atom {g h : G} (hg : g ∈ dimensionSubgroup k G m)
    (hh : h ∈ dimensionSubgroup k G n) :
    (delta K g-1)*(delta K h-1)-(delta K h-1)*(delta K g-1) ∈ primitive K G (m+n) := by
  have hc := commutator_mem k G hg hh
  have hi := deep (mul_mem_add K G (source hc) (aug_diff (h*g)))
  have he := (primitive K G (m+n)).add_mem hi (atom hc)
  rw [mul_sub,mul_one,sub_add_cancel,sub_mul,one_mul,delta_mul,
    show g*h*g⁻¹*h⁻¹*(h*g)=g*h by group] at he
  have hz : (delta K g-1)*(delta K h-1)-(delta K h-1)*(delta K g-1) =
      delta K (g*h) - delta K (h*g) := by
    rw [← delta_mul,← delta_mul]
    noncomm_ring
  rwa [hz]

theorem bracket_mem (hx : x ∈ primitive K G m) (hy : y ∈ primitive K G n) :
    x*y-y*x ∈ primitive K G (m+n) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_mul,mul_add,add_sub_add_comm]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [smul_mul_assoc,mul_smul_comm,← smul_sub];exact Submodule.smul_mem _ _ ha
  | mem x hx =>
    rcases hx with ⟨g,hg,rfl⟩|ha
    · induction hy using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ ha hb => rw [mul_add,add_mul,add_sub_add_comm]; exact Submodule.add_mem _ ha hb
      | smul _ _ _ ha => rw [mul_smul_comm,smul_mul_assoc,← smul_sub];exact Submodule.smul_mem _ _ ha
      | mem y hy =>
        rcases hy with ⟨h,hh,rfl⟩|hb
        · exact bracket_atom hg hh
        have hl := mul_mem_add K G (source hg) hb
        have hr := mul_mem_add K G hb (source hg)
        rw [show n+1+m=m+n+1 by omega] at hr
        exact deep ((power K G (m+n+1)).sub_mem hl hr)
    have hl := mul_mem_add K G ha (below hy)
    have hr := mul_mem_add K G (below hy) ha
    rw [show m+1+n=m+n+1 by omega] at hl
    rw [show n+(m+1)=m+n+1 by omega] at hr
    exact deep ((power K G (m+n+1)).sub_mem hl hr)

theorem square_direction (hx : x ∈ primitive K G n) : x*x ∈ primitive K G (n+n) := by
  let : CharP (A K G) 2 := charP_of_injective_algebraMap (algebraMap k (A K G)).injective 2
  have neg (a : A K G) : -a = a := neg_eq_of_add_eq_zero_left (Slope.twice _)
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b ha hb hu hv =>
    have he : (a+b)*(a+b)=a*a+b*b+(a*b-b*a) := by
      rw [sub_eq_add_neg,neg]
      noncomm_ring
    rw [he]
    exact Submodule.add_mem _ (Submodule.add_mem _ hu hv)
      (bracket_mem ha hb)
  | smul c a _ ha =>
    rw [smul_mul_assoc,mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ha)
  | mem z hz =>
    rcases hz with ⟨g,hg,rfl⟩|hz
    · have hh := square_mem k G hg
      rw [two_mul] at hh
      have he : (delta K g-1)*(delta K g-1)=delta K (g^2)-1 := by
        rw [sub_mul,mul_sub,one_mul,mul_one,delta_mul,← pow_two]
        simp only [sub_eq_add_neg,neg]
        rw [add_assoc,← add_assoc (delta K g),Slope.twice,zero_add]
      rw [he]
      exact atom hh
    have hh := mul_mem_add K G (power_succ_le K G n hz) hz
    exact deep hh

variable {w : ℕ → ℕ} {S : Finset ℕ} {z : ℕ → A K G}

theorem from_directions (hz : ∀ i ∈ S, z i ∈ primitive K G (w i))
    (hs : ∀ n, 0 < n → primitive K G n ≤ singletons z w S n ⊔ power K G (n+1))
    (hw : ∀ i ∈ S, 0 < w i) : Directions z w S where
  member _ hi := below (hz _ hi)
  tangent := tangent.trans (hs _ (by decide))
  bracket _ hi _ hj := hs _ (Nat.add_pos_left (hw _ hi) _) (bracket_mem (hz _ hi) (hz _ hj))
  square _ hi := hs _ (Nat.add_pos_left (hw _ hi) _) (square_direction (hz _ hi))

def grade (K G : Type) [Field K] [Group G] (n : ℕ) :=
  (primitive K G n).map (power K G (n+1)).mkQ

variable [Fintype G]

theorem grade_bound [hn : Fact (1 ≤ n)] :
    finrank K (grade K G n) ≤ layerRank G n := by
  let B := Module.finBasis k (LayerVector G n)
  let e := layerLinearEmbedding G n
  let p := (power k G (n+1)).mkQ
  let q := (power K G (n+1)).mkQ
  choose a ha using (fun i : Fin (layerRank G n) =>
    (power k G (n+1)).mkQ_surjective (e (B i)))
  let b := fun i => q (includeK K G (a i))
  let T := Submodule.span K (Set.range b)
  have he (v : LayerVector G n) : ∃ z, p z = e v ∧ q (includeK K G z) ∈ T := by
    have hv : v ∈ Submodule.span k (Set.range B) := by rw [B.span_eq]; trivial
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      exact ⟨a i,ha i,Submodule.subset_span ⟨i,rfl⟩⟩
    | zero => exact ⟨0,by simp,by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨z,hz,hz'⟩ := hv
      obtain ⟨u,hu,hu'⟩ := hw
      exact ⟨z+u,by rw [map_add,hz,hu,map_add],by rw [map_add,map_add]; exact T.add_mem hz' hu'⟩
    | smul c v _ hv =>
      rcases (by decide : ∀ c : k, c=0 ∨ c=1) c with rfl|rfl
      · rw [zero_smul]; exact ⟨0,by simp,by simp⟩
      rwa [one_smul]
  have hs : grade K G n ≤ T := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ (⟨g,hg,rfl⟩|hz)
    · let v : LayerVector G n := Additive.ofMul
        ((QuotientGroup.mk' (layerDenominator k G n)) ⟨g,hg⟩)
      obtain ⟨z,hz,hz'⟩ := he v
      have hv : e v = p (delta k g-1) := rfl
      have hm : delta k g-1-z ∈ power k G (n+1) := by
        apply (Submodule.Quotient.mk_eq_zero _).mp
        change p _ = 0
        rw [map_sub,hz,hv,sub_self]
      have hi : q (includeK K G (delta k g-1-z)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (lift_mem hm)
      rw [map_sub (includeK K G),map_sub (includeK K G),delta_map,map_one,map_sub q,sub_eq_zero] at hi
      change q (delta K g-1) ∈ T
      rwa [hi]
    · rename_i z
      change q z ∈ T
      rw [show q z = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hz]
      exact T.zero_mem
  have ht := (Submodule.finrank_mono hs).trans (finrank_range_le_card b)
  rwa [Fintype.card_fin] at ht

theorem total_grade (h : IsPGroup 2 G) :
    2^(∑ i ∈ Finset.range (Nat.card G), finrank K (grade K G (i+1))) ≤ Nat.card G := by
  conv => rhs; rw [card_eq_two_pow_sum_layerRanks G h]
  apply Nat.pow_le_pow_right (by decide)
  apply Finset.sum_le_sum
  intro i _
  let : Fact (1 ≤ i+1) := ⟨by omega⟩
  exact grade_bound

theorem complement {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (U V' : Submodule K V) (h : V' ≤ U) :
    ∃ d : ℕ, ∃ b : Fin d → V, d + finrank K V' = finrank K U ∧
      Submodule.span K (Set.range b) ≤ U ∧ U ≤ Submodule.span K (Set.range b) ⊔ V' := by
  obtain ⟨W,hW⟩ := Submodule.exists_isCompl V'
  let X := U ⊓ W
  have hs : X ⊔ V' = U := by
    refine le_antisymm (sup_le inf_le_left h) ?_
    intro x hx
    have ht : x ∈ V' ⊔ W := by rw [hW.sup_eq_top]; trivial
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp ht
    have hz' := U.sub_mem hx (h hy)
    rw [add_sub_cancel_left] at hz'
    exact Submodule.mem_sup.mpr ⟨z,⟨hz',hz⟩,y,hy,add_comm _ _⟩
  have hd : Disjoint X V' := hW.disjoint.symm.mono_left inf_le_right
  let b := Module.finBasis K X
  refine ⟨_,X.subtype ∘ b,?_,?_⟩
  · have he := Submodule.finrank_sup_add_finrank_inf_eq X V'
    rw [hs,hd.eq_bot,finrank_bot,add_zero] at he
    exact he.symm
  · rw [Set.range_comp,Submodule.span_image,b.span_eq,Submodule.map_subtype_top,hs]
    exact ⟨inf_le_left,le_rfl⟩

omit [Algebra k K] in
theorem recover {z : ℕ → A K G} {w : ℕ → ℕ} {S : Finset ℕ}
    (h : grade K G n ≤ (singletons z w S n).map (power K G (n+1)).mkQ) :
    primitive K G n ≤ singletons z w S n ⊔ power K G (n+1) := by
  intro a ha
  obtain ⟨u,hu,he⟩ := h (show (power K G (n+1)).mkQ a ∈ grade K G n from ⟨a,ha,rfl⟩)
  have hm : a-u ∈ power K G (n+1) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (power K G (n+1)).mkQ _ = 0
    rw [map_sub,he,sub_self]
  exact Submodule.mem_sup.mpr ⟨u,hu,a-u,hm,by abel⟩

end
end UnitDistance.Ihara.Symbols
