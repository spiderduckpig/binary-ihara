module

public import UnitDistance.BinaryTower.DirectWordSpan

@[expose] public section

/-! Pair relations in the associated graded suffice for all the
filtered spanning and straightening conditions. No independence theorem
is needed for this direction. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Bill Bill.PBW GroupAugmentation
noncomputable section
namespace BasisChange

variable {K G : Type} [Field K] [Group G] {S : Finset ℕ}
    {w : ℕ → ℕ} {y : ℕ → A K G} {m n : ℕ}

structure Directions (y : ℕ → A K G) (w : ℕ → ℕ) (S : Finset ℕ) : Prop where
  member : ∀ i ∈ S, y i ∈ power K G (w i)
  tangent : power K G 1 ≤ singletons y w S 1 ⊔ power K G 2
  bracket : ∀ i ∈ S, ∀ j ∈ S, y i*y j-y j*y i ∈
    singletons y w S (w i+w j) ⊔ power K G (w i+w j+1)
  square : ∀ i ∈ S, y i*y i ∈ singletons y w S (w i+w i) ⊔ power K G (w i+w i+1)

variable {N : ℕ} (hN : power K G N = ⊥) (h : Directions y w S)

theorem word_value (h : Directions y w S) (l : List ℕ) (hl : allowed S l) :
    mon y l ∈ power K G (wt w l) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [mon,List.map_cons,List.prod_cons,wt_cons]
    exact mul_mem_add K G (h.member _ (hl _ (by simp)))
      (ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)))

include hN h

theorem high (n : ℕ) : singletons y w S n ⊔ power K G (n+1) ≤
    lower (operations K (A K G) y) w S 1 n 2 := by
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,⟨hi,he⟩,rfl⟩
    exact Submodule.subset_span ⟨[i],⟨by simpa [allowed] using hi,
      .inr ⟨by simp [wt,he],by simp⟩⟩,by simp [op_one,mon]⟩
  apply (generates h.tangent hN (n+1)).trans
  apply Submodule.span_le.mpr
  rintro _ ⟨l,⟨hl,hn⟩,rfl⟩
  exact Submodule.subset_span ⟨l,⟨hl,.inl hn⟩,op_one K y l⟩

theorem cutoff (l : List ℕ) (hl : allowed S l) (hn : N ≤ wt w l) : mon y l = 0 := by
  have hh := power_antitone K G hn (word_value h l hl)
  rwa [hN,Submodule.mem_bot] at hh

theorem restrict : Restricted (operations K (A K G) y) w S := by
  constructor
  · intro i hi j hj z
    have hm := move_lower z (high hN h _ (h.bracket i hi j hj))
    rw [sub_smul,mul_smul,mul_smul] at hm
    exact hm
  · intro i hi z
    have hm := move_lower z (high hN h _ (h.square i hi))
    rw [mul_smul] at hm
    exact hm
  exact ⟨N,fun l hl hn z => by rw [op_run,cutoff hN h _ hl hn,zero_smul]⟩

theorem ladder : Ladder K (fun n => (power K G n).toAddSubgroup) y w S := by
  refine ⟨h.member,?_,fun i hi j hj => high hN h _ (h.bracket i hi j hj),
    fun i hi => high hN h _ (h.square i hi),⟨N,cutoff hN h⟩⟩
  intro n r hr
  have hu := generates h.tangent hN n hr
  apply (show words y w S n ≤ earlier (operations K (A K G) y) w S 1 n (S.card+1)
    from ?_) hu
  apply Submodule.span_le.mpr
  rintro _ ⟨l,⟨hl,hn⟩,rfl⟩
  have hm : mon y l ∈ lower (operations K (A K G) y) w S 1 n (l.length+1) :=
    Submodule.subset_span ⟨l,⟨hl,by omega⟩,op_one K y l⟩
  apply (show earlier (operations K (A K G) y) w S 1 n (l.length+1) ≤ _ from ?_)
    ((restrict hN h).lower_le hm)
  apply Submodule.span_mono
  rintro _ ⟨s,⟨hs,he⟩,rfl⟩
  exact ⟨s,⟨hs,by have := Finset.card_le_card hs; omega⟩,rfl⟩

end BasisChange
end

end UnitDistance.BinaryTower.DirectGrowth
