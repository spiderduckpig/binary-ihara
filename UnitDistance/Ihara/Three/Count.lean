module

public import UnitDistance.Ihara.Three.Flags
public import UnitDistance.Ihara.Delays.Frame
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

/-!
# Counting leading masks in a filtered left ideal

Every leading mask supplies a representative for each of its supersets.
Replace the corresponding ordered monomials simultaneously. The new
family still spans by triangularity, so the frame cardinality makes it
a basis. Counting this basis degree by degree charges each mask once,
including when several prescribed masks are contained in it.
-/

namespace UnitDistance.Ihara.Three
open Finset Module
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {k B : Type} [Field k] [Ring B] [Algebra k B]
    {F U : Flag k B} {m : ℕ} {t : ℚ}

namespace MaskCount
variable (T : Delays.Frame F)

/-- Higher filtration degree comes first, then fewer or smaller factors. -/
def prior (u v : ↥T.S.powerset) : Prop :=
  T.deg v.val < T.deg u.val ∨
    (T.deg u.val = T.deg v.val ∧ Delays.fewer u.val v.val)

theorem ordered : WellFounded (prior T) := by
  let _ : IsStrictOrder (↥T.S.powerset) (prior T) :=
    { irrefl := by
        intro i
        simp only [prior,Delays.fewer]
        omega
      trans := by
        intro i j l hi hj
        simp only [prior,Delays.fewer] at *
        omega }
  exact Set.wellFoundedOn_univ.mp Set.finite_univ.wellFoundedOn

theorem triangular (hf : Ranks.Filtered F) {z : ↥T.S.powerset → B}
    (hz : ∀ u, z u - T.term u.val ∈ T.low u.val) :
    LinearIndependent k z := by
  let V := Submodule.span k (Set.range z)
  have hw := ordered T
  have hterm (u : ↥T.S.powerset) : T.term u.val ∈ V := by
    induction u using hw.induction with
    | h u ih =>
      have hlo : T.low u.val ≤ V := by
        apply sup_le
        · apply (T.span_at _).trans
          apply Submodule.span_le.mpr
          rintro _ ⟨⟨v,hv⟩,rfl⟩
          exact ih v (.inl hv)
        · apply Submodule.span_le.mpr
          rintro _ ⟨v,hv,hd,hlt,rfl⟩
          exact ih ⟨v,mem_powerset.mpr hv⟩ (.inr ⟨hd,hlt⟩)
      have hzu : z u ∈ V := Submodule.subset_span ⟨u,rfl⟩
      simpa only [sub_sub_cancel] using V.sub_mem hzu (hlo (hz u))
  apply linearIndependent_of_top_le_span_of_card_eq_finrank _ ((Fintype.card_coe _).trans T.card)
  rw [← hf.whole]
  apply (T.span_at 0).trans
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  exact hterm u.val

theorem independent (hf : Ranks.Filtered F) :
    LinearIndependent k (fun u : ↥T.S.powerset => T.term u.val) :=
  triangular T hf (fun _ => by simp)

theorem deg_lt (hf : Ranks.Filtered F) (hm : F m = ⊥)
    {u : Finset ℕ} (hu : u ∈ T.S.powerset) : T.deg u < m := by
  by_contra! h
  have hz := hf.anti h (T.term_mem hf (mem_powerset.mp hu))
  rw [hm,Submodule.mem_bot] at hz
  exact (independent T hf).ne_zero ⟨u,hu⟩ hz

variable [FiniteDimensional k B]

theorem rank_lower {z : ↥T.S.powerset → B} (hz : LinearIndependent k z)
    {s : Finset (Finset ℕ)} {V : Submodule k B} (hs : s ⊆ T.S.powerset)
    (hv : ∀ u : ↥T.S.powerset, u.val ∈ s → z u ∈ V) :
    s.card ≤ finrank k V := by
  let inc : ↥s → ↥T.S.powerset := fun u => ⟨u.val,hs u.property⟩
  have hi : Function.Injective inc := fun _ _ e =>
    Subtype.ext (congrArg (fun u : ↥T.S.powerset => u.val) e)
  have h : Submodule.span k (Set.range (z ∘ inc)) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact hv (inc u) u.property
  have hd := Submodule.finrank_mono h
  rwa [finrank_span_eq_card (hz.comp inc hi), Fintype.card_coe] at hd

theorem filtration_rank (hf : Ranks.Filtered F) (n : ℕ) :
    finrank k (F n) = (T.S.powerset.filter (fun u => n ≤ T.deg u)).card := by
  apply le_antisymm
  · let s := T.S.powerset.filter (fun u => n ≤ T.deg u)
    let b : ↥s → B := fun u => T.term u.val
    have h : F n ≤ Submodule.span k (Set.range b) := by
      apply (T.span_at n).trans
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨u,hd⟩,rfl⟩
      exact Submodule.subset_span ⟨⟨u.val,mem_filter.mpr ⟨u.property,hd⟩⟩,rfl⟩
    exact (Submodule.finrank_mono h).trans ((finrank_range_le_card b).trans_eq (Fintype.card_coe _))
  · refine rank_lower T (independent T hf) (filter_subset _ _) ?_
    intro u hu
    exact hf.anti (mem_filter.mp hu).2 (T.term_mem hf (mem_powerset.mp u.property))

theorem size_eq (hf : Ranks.Filtered F) (n : ℕ) :
    Ranks.size F n = ∑ u ∈ T.S.powerset, if T.deg u + 1 ≤ n then (1:ℚ) else 0 := by
  have hr := Submodule.finrank_quotient_add_finrank (F n)
  rw [filtration_rank T hf,← T.card] at hr
  have hc := card_filter_add_card_filter_not (s:=T.S.powerset) (fun u => T.deg u + 1 ≤ n)
  simp only [Nat.add_one_le_iff,not_lt] at hc
  simp only [Ranks.size,Nat.add_one_le_iff,sum_boole]
  exact congrArg (fun x : ℕ => (x : ℚ)) (Nat.add_right_cancel (hr.trans hc.symm))

end MaskCount

variable [FiniteDimensional k B]

/-- All frame monomials occur at their declared degrees. -/
theorem frame_product (T : Delays.Frame F) (ht : 0 < t) (hf : Ranks.Filtered F)
    (hm : F m = ⊥) :
    (∏ i ∈ T.S, (1 + t^(T.w i))) = Ranks.hilbert F t m := by
  rw [Ranks.hilbert,eq_div_iff ht.ne',prod_one_add,sum_mul,funext (MaskCount.size_eq T hf),
    _root_.Ihara.mass_sum t m T.S.powerset (fun u n => if T.deg u + 1 ≤ n then 1 else 0)]
  refine sum_congr rfl fun u hu => ?_
  rw [Delays.mass_gate,ite_eq_left (show T.deg u + 1 ≤ m from MaskCount.deg_lt T hf hm hu),
    pow_succ,prod_pow_eq_pow_sum]
  rfl

namespace MaskCount
variable (T : Delays.Frame F)

omit [FiniteDimensional k B] in
theorem propagate (hf : Ranks.Filtered F) (hl : Left F U)
    {u v : Finset ℕ} (h : ∃ z ∈ U (T.deg u), z - T.term u ∈ T.low u)
    (hu : u ⊆ v) (hv : v ⊆ T.S) :
    ∃ z ∈ U (T.deg v), z - T.term v ∈ T.low v := by
  suffices ∀ w : Finset ℕ, u ∪ w ⊆ T.S →
      ∃ z ∈ U (T.deg (u ∪ w)), z - T.term (u ∪ w) ∈ T.low (u ∪ w) by
    simpa only [union_eq_right.mpr hu] using this v (by rwa [union_eq_right.mpr hu])
  intro w
  induction w using Finset.induction_on with
  | empty => simpa using (fun _ : u ⊆ T.S => h)
  | @insert i w _ ih =>
    rw [union_insert]
    intro hs
    obtain ⟨hi,hsub⟩ := insert_subset_iff.mp hs
    by_cases hin : i ∈ u ∪ w
    · rw [insert_eq_of_mem hin]
      exact ih hsub
    obtain ⟨z,hz,he⟩ := ih hsub
    refine ⟨T.y i * z,?_,T.multiply_lead hf hsub hi hin he⟩
    rw [T.deg_insert hin]
    exact hl (T.ladder.member i hi) hz

/-- Count the selected degree-n masks together with the whole next layer. -/
theorem layer (hf : Ranks.Filtered F) (hu : Valid F U) (n : ℕ)
    (s : Finset (Finset ℕ)) (hs : s ⊆ T.S.powerset)
    (hlead : ∀ v ∈ s, ∃ z ∈ U (T.deg v), z - T.term v ∈ T.low v) :
    ((s.filter (fun v => T.deg v = n)).card : ℚ) ≤
      (finrank k (U n) : ℚ) - (finrank k (F (n+1)) : ℚ) := by
  let A := s.filter (fun v => T.deg v = n)
  let D := T.S.powerset.filter (fun v => n+1 ≤ T.deg v)
  have hd : Disjoint A D := by
    rw [disjoint_left]
    intro u ha hb
    exact Nat.not_succ_le_self n ((mem_filter.mp ha).2 ▸ (mem_filter.mp hb).2)
  have hsub : A ∪ D ⊆ T.S.powerset :=
    union_subset ((filter_subset _ _).trans hs) (filter_subset _ _)
  have he (v : ↥T.S.powerset) :
      ∃ z, z - T.term v.val ∈ T.low v.val ∧ (v.val ∈ A ∪ D → z ∈ U n) := by
    by_cases h : v.val ∈ A
    · obtain ⟨hv,hn⟩ := mem_filter.mp h
      obtain ⟨z,hz,hz'⟩ := hlead v.val hv
      exact ⟨z,hz',fun _ => hn ▸ hz⟩
    refine ⟨T.term v.val,by simp,fun hmem => ?_⟩
    have hv := (mem_union.mp hmem).resolve_left h
    exact (hu n).1 (hf.anti (mem_filter.mp hv).2 (T.term_mem hf (mem_powerset.mp v.property)))
  choose z hz hz' using he
  have hc := rank_lower T (triangular T hf hz) hsub hz'
  rw [card_union_of_disjoint hd] at hc
  rw [le_sub_iff_add_le,filtration_rank T hf]
  exact_mod_cast hc

end MaskCount

/-- Each mask containing at least one specified initial term contributes
its weight to the graded size, independently of overlaps. -/
theorem count (T : Delays.Frame F) (masks : Finset (Finset ℕ))
    (ht : 0 < t) (hf : Ranks.Filtered F) (hm : F m = ⊥)
    (hu : Valid F U) (hl : Left F U)
    (lead : ∀ u ∈ masks, ∃ z ∈ U (T.deg u), z - T.term u ∈ T.low u) :
    (∑ v ∈ T.S.powerset with (∃ u ∈ masks, u ⊆ v), t^(T.deg v)) ≤ sz F t m U := by
  let s := T.S.powerset.filter (fun v => ∃ u ∈ masks, u ⊆ v)
  have hs : s ⊆ T.S.powerset := filter_subset _ _
  have hd : ∀ v ∈ s, T.deg v ∈ range m := fun _ hv =>
    mem_range.mpr (MaskCount.deg_lt T hf hm (hs hv))
  have hlead : ∀ v ∈ s, ∃ z ∈ U (T.deg v), z - T.term v ∈ T.low v := by
    intro v hv
    obtain ⟨hsub,u,hu',huv⟩ := mem_filter.mp hv
    exact MaskCount.propagate T hf hl (lead u hu') huv (mem_powerset.mp hsub)
  rw [← sum_fiberwise_of_maps_to' hd (fun n => t^n),sz]
  refine sum_le_sum fun n _ => ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (MaskCount.layer T hf hu n s hs hlead) (pow_nonneg ht.le _)

end
end UnitDistance.Ihara.Three
