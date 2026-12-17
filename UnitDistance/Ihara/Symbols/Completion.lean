module

public import UnitDistance.Ihara.Symbols.Primitive

@[expose] public section

/-! Complete a finite homogeneous independent family to filtered PBW
directions. The size of the resulting powerset is forced by spanning
and the dimension subgroup bound, even over an infinite field. -/
namespace UnitDistance.Ihara.Symbols
open UnitDistance.BinaryTower GroupAugmentation Module Finset
open DirectGrowth DirectGrowth.BasisChange DirectGrowth.ExtendField
open Bill Bill.PBW
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
noncomputable section

variable {K G : Type} [Field K] [Group G] {b : ℕ}
    {w : ℕ → ℕ} {y : ℕ → A K G}

def block (b : ℕ) (w : ℕ → ℕ) (n : ℕ) := (range b).filter fun i => w i = n

def project (b : ℕ) (w : ℕ → ℕ) (y : ℕ → A K G) (n : ℕ) (i : ↥(block b w n)) :=
  (power K G (n+1)).mkQ (y i)

structure Initial (b : ℕ) (w : ℕ → ℕ) (y : ℕ → A K G) : Prop where
  pos : ∀ i < b, 0 < w i
  mem : ∀ i < b, y i ∈ primitive K G (w i)
  lin : ∀ n, LinearIndependent K (project b w y n)

theorem ladder_spans {S : Finset ℕ}
    (h : Ladder K (fun n => (power K G n).toAddSubgroup) y w S) :
    Submodule.span K (Set.range (fun u : ↥S.powerset => mon y (order u.val))) = ⊤ := by
  apply top_unique
  intro x _
  apply (show earlier (operations K (A K G) y) w S 1 0 (S.card+1) ≤ _ from ?_)
    (h.span 0 x (by trivial))
  apply Submodule.span_le.mpr
  rintro _ ⟨s,⟨hs,_⟩,rfl⟩
  apply Submodule.subset_span
  exact ⟨⟨s,mem_powerset.mpr hs⟩,(op_one K y (order s)).symm⟩

variable [Fintype G]

theorem ladder_count {S : Finset ℕ}
    (h : Ladder K (fun n => (power K G n).toAddSubgroup) y w S) :
    finrank K (A K G) ≤ S.powerset.card := by
  have hm := finrank_range_le_card (R:=K) (fun u : ↥S.powerset => mon y (order u.val))
  rwa [Set.finrank,ladder_spans h,finrank_top,Fintype.card_coe] at hm

def extra (K G : Type) [Field K] [Group G] [Fintype G]
    (b : ℕ) (w : ℕ → ℕ) (n : ℕ) :=
  finrank K (grade K G n) - (block b w n).card

namespace Initial
variable (h : Initial b w y)
include h

omit [Fintype G] in
theorem inside (n : ℕ) :
    Submodule.span K (Set.range (project b w y n)) ≤ grade K G n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨hi,he⟩ := mem_filter.mp i.property
  have hh := h.mem _ (mem_range.mp hi)
  rw [he] at hh
  exact ⟨_,hh,rfl⟩

theorem dimensions (n : ℕ) :
    extra K G b w n + (block b w n).card = finrank K (grade K G n) := by
  have hm := Submodule.finrank_mono (h.inside n)
  rw [finrank_span_eq_card (h.lin n),Fintype.card_coe] at hm
  exact Nat.sub_add_cancel hm

variable [Algebra (ZMod 2) K]

theorem supplement (n : ℕ) :
    ∃ a : Fin (extra K G b w n) → A K G, (∀ i, a i ∈ primitive K G n) ∧
      grade K G n ≤ Submodule.span K (Set.range ((power K G (n+1)).mkQ ∘ a)) ⊔
        Submodule.span K (Set.range (project b w y n)) := by
  obtain ⟨d,v,hd,hb,hs⟩ := complement _ _ (h.inside n)
  rw [finrank_span_eq_card (h.lin n),Fintype.card_coe] at hd
  have he : d = extra K G b w n := Nat.add_right_cancel (hd.trans (h.dimensions n).symm)
  subst d
  have hm (i : Fin (extra K G b w n)) :
      ∃ z ∈ primitive K G n, (power K G (n+1)).mkQ z = v i :=
    hb (Submodule.subset_span ⟨i,rfl⟩)
  choose a ha he using hm
  exact ⟨a,ha,by rw [show (power K G (n+1)).mkQ ∘ a = v from funext he]; exact hs⟩

theorem max_degree (hp : IsPGroup 2 G) (i : ℕ) (hi : i < b) : w i < Nat.card G := by
  by_contra! hge
  have hz := power_antitone K G hge (below (h.mem i hi))
  rw [nilpotent hp,Submodule.mem_bot] at hz
  let j : ↥(block b w (w i)) := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,rfl⟩⟩
  apply (h.lin (w i)).ne_zero j
  change (power K G (w i+1)).mkQ (y i) = 0
  rw [hz,map_zero]

theorem sum_block (hp : IsPGroup 2 G) :
    (∑ i ∈ range (Nat.card G), (block b w (i+1)).card) = b := by
  have he (n : ℕ) : block b w (n+1) = (range b).filter (fun i => w i - 1 = n) := by
    ext i
    simp only [block,mem_filter,mem_range]
    by_cases hi : i < b
    · have := h.pos i hi
      omega
    simp [hi]
  simp_rw [he]
  have hmap : (range b : Set ℕ).MapsTo (fun i => w i - 1) (range (Nat.card G)) := by
    intro i hi
    have := h.max_degree hp i (mem_range.mp hi)
    exact mem_range.mpr (by change w i - 1 < Nat.card G; omega)
  rw [← card_eq_sum_card_fiberwise hmap,card_range]

/-- Both the actual lifts and their weights are fixed on the prescribed
prefix. The extension is uniform in the desired filtration precision. -/
theorem complete (hp : IsPGroup 2 G) :
    ∃ (z : ℕ → A K G) (u : ℕ → ℕ) (S : Finset ℕ),
      (∀ i < b, i ∈ S ∧ u i = w i ∧ z i = y i) ∧
      Ladder K (fun n => (power K G n).toAddSubgroup) z u S ∧
      S.powerset.card = finrank K (A K G) := by
  choose a ha hs using h.supplement
  let I := Σ i : Fin (Nat.card G), Fin (extra K G b w (i.val+1))
  let e := Fintype.equivFin I
  let tag : I → ℕ := fun p => b + (e p).val
  have hin : Function.Injective tag := by
    intro p q hv
    exact e.injective (Fin.ext (Nat.add_left_cancel hv))
  let S := range b ∪ (univ : Finset I).image tag
  let z := Function.extend tag (fun p : I => a (p.1.val+1) p.2) y
  let u := Function.extend tag (fun p : I => p.1.val+1) w
  have fixed (i : ℕ) (hi : i < b) : i ∈ S ∧ u i = w i ∧ z i = y i := by
    have h0 : i ∉ Set.range tag := by
      rintro ⟨p,rfl⟩
      unfold tag at hi
      omega
    exact ⟨mem_union_left _ (mem_range.mpr hi),Function.extend_apply' _ _ _ h0,
      Function.extend_apply' _ _ _ h0⟩
  have spare (p : I) : tag p ∈ S ∧ u (tag p) = p.1.val+1 ∧ z (tag p) = a (p.1.val+1) p.2 :=
    ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ p)),hin.extend_apply _ _ _,
      hin.extend_apply _ _ _⟩
  have hd : Directions z u S := by
    apply from_directions
    · intro i hi
      rcases mem_union.mp hi with hi|hi
      · obtain ⟨_,hu,hz⟩ := fixed i (mem_range.mp hi)
        rw [hu,hz]
        exact h.mem _ (mem_range.mp hi)
      obtain ⟨p,_,rfl⟩ := mem_image.mp hi
      rw [(spare p).2.1,(spare p).2.2]
      exact ha _ _
    · intro n hn
      by_cases hh : Nat.card G ≤ n
      · have ht := (show primitive K G n ≤ power K G n from below).trans
          (power_antitone K G hh)
        rw [nilpotent hp] at ht
        exact ht.trans bot_le
      apply recover
      apply (hs n).trans
      apply sup_le
      · apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        cases n with
        | zero => omega
        | succ n =>
          let p : I := ⟨⟨n,by omega⟩,i⟩
          obtain ⟨hi,hu,hz⟩ := spare p
          refine ⟨z (tag p),Submodule.subset_span ⟨_,⟨hi,hu⟩,rfl⟩,?_⟩
          rw [hz]
          rfl
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨hi,he⟩ := mem_filter.mp i.property
      obtain ⟨hm,hu,hz⟩ := fixed _ (mem_range.mp hi)
      refine ⟨z i.val,Submodule.subset_span ⟨_,⟨hm,hu.trans he⟩,rfl⟩,?_⟩
      rw [hz]
      rfl
    · intro i hi
      rcases mem_union.mp hi with hi|hi
      · rw [(fixed _ (mem_range.mp hi)).2.1]
        exact h.pos _ (mem_range.mp hi)
      obtain ⟨p,_,rfl⟩ := mem_image.mp hi
      rw [(spare p).2.1]
      omega
  have hL := ladder (nilpotent hp) hd
  refine ⟨z,u,S,fixed,hL,le_antisymm ?_ (ladder_count hL)⟩
  have hdis : Disjoint (range b) ((univ : Finset I).image tag) := by
    rw [Finset.disjoint_left]
    intro i hi hm
    obtain ⟨p,_,rfl⟩ := mem_image.mp hm
    have := mem_range.mp hi
    unfold tag at this
    omega
  have hc : S.card = ∑ i ∈ range (Nat.card G), finrank K (grade K G (i+1)) := by
    rw [show S = range b ∪ (univ : Finset I).image tag by rfl,card_union_of_disjoint hdis,
      card_range,card_image_of_injective _ hin,card_univ]
    dsimp only [I]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin,← h.dimensions]
    rw [sum_add_distrib,h.sum_block hp,add_comm]
    exact congrArg (· + b) (Fin.sum_univ_eq_sum_range (fun n => extra K G b w (n+1)) _)
  rw [card_powerset,hc,Module.finrank_eq_card_basis (MonoidAlgebra.basis G K),
    ← Nat.card_eq_fintype_card]
  exact total_grade hp

end Initial
end
end UnitDistance.Ihara.Symbols
