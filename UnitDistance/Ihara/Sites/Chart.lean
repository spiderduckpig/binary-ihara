module

public import UnitDistance.Ihara.Sites.Loss
public import UnitDistance.Ihara.Sites.Unramified

@[expose] public section

/-!
# Partition and fill the binary frame

The new index type lists first the wild sites, then the marked rational sites,
then every remaining pole. The equivalence of index types transports the
Euler characteristic. On this chart the group at a wild slot is exactly
the prescribed group and an auxiliary group is cyclic of order `2^r`.
-/

namespace UnitDistance.Ihara.Sites
open _root_.Ihara Curve Six Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2300

variable {S : Type} {f : S → ℕ} {n g₀ : ℕ} (s : SeedData S f n g₀)

abbrev Aux := {i : s.I // i ∉ Set.range s.wild ∧ i ∉ Set.range s.split}

abbrev Indices := S ⊕ Fin n ⊕ Aux s

abbrev toSlot : Indices s → s.I
  | .inl j => s.wild j
  | .inr (.inl j) => s.split j
  | .inr (.inr j) => j.val

theorem toSlot_injective : Function.Injective (toSlot s) := by
  rintro (x | (x | x)) (y | (y | y)) h
  · exact congrArg Sum.inl (s.wild.injective h)
  · exact False.elim (s.disjoint y x h.symm)
  · exact False.elim (y.property.1 ⟨x,h⟩)
  · exact False.elim (s.disjoint x y h)
  · exact congrArg (fun a => Sum.inr (Sum.inl a)) (s.split.injective h)
  · exact False.elim (y.property.2 ⟨x,h⟩)
  · exact False.elim (x.property.1 ⟨y,h.symm⟩)
  · exact False.elim (x.property.2 ⟨y,h.symm⟩)
  · exact congrArg (fun a : Aux s => Sum.inr (Sum.inr a)) (Subtype.ext h)

theorem toSlot_surjective : Function.Surjective (toSlot s) := by
  intro i
  by_cases hw : i ∈ Set.range s.wild
  · obtain ⟨j,rfl⟩ := hw
    exact ⟨.inl j,rfl⟩
  by_cases hs : i ∈ Set.range s.split
  · obtain ⟨j,rfl⟩ := hs
    exact ⟨.inr (.inl j),rfl⟩
  exact ⟨.inr (.inr ⟨i,hw,hs⟩),rfl⟩

def slotEquiv : Indices s ≃ s.I :=
  Equiv.ofBijective (toSlot s) ⟨toSlot_injective s,toSlot_surjective s⟩

local instance finite_indices : Finite (Indices s) := Finite.of_injective _ (toSlot_injective s)

abbrev chart : SeedData S f n g₀ where
  K := s.K
  I := Indices s
  t := s.t
  frame :=
    { slot := fun i => s.frame.slot (toSlot s i)
      separating := s.frame.separating
      poles := fun i => s.frame.poles (toSlot s i)
      other_chart := by
        intro y hy hv
        apply s.frame.other_chart y hy
        intro i
        obtain ⟨j,rfl⟩ := toSlot_surjective s i
        exact hv j
      euler := by
        apply s.frame.euler.transfer _ LinearMap.id Function.bijective_id
          (LinearEquiv.piCongrLeft F (fun i => (s.P i).W) (slotEquiv s)).symm
        intro x
        rfl }
  positive := s.positive
  split := ⟨fun j => .inr (.inl j),fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  split_card := s.split_card
  wild := ⟨fun j => .inl j,fun _ _ h => Sum.inl.inj h⟩
  wild_card := s.wild_card
  disjoint := fun _ _ h => nomatch h

theorem wild_finrank (j : S) : finrank (ZMod 2) (s.R (s.wild j)) = f j := by
  have h : Nat.card (s.R (s.wild j)) =
      Nat.card (ZMod 2) ^ finrank (ZMod 2) (s.R (s.wild j)) :=
    Module.natCard_eq_pow_finrank (K := ZMod 2)
  rw [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at h
  exact Nat.pow_right_injective (by decide : 1 < 2) (h.symm.trans (s.wild_card j))

variable (W : ∀ j, Model (s.R (s.wild j))) (r : ℕ)

/-- The exponent `r` is arbitrary and may be chosen after a global size bound. -/
abbrev models (i : Indices s) : Model ((chart s).R i) :=
  match i with
  | .inl j => W j
  | .inr (.inl j) => unramified (s.R (s.split j)) 0
  | .inr (.inr j) => unramified (s.R j.val) r

abbrev assignment := places (chart s) (models s W r)

theorem split (j : Fin n) : Subsingleton (models s W r ((chart s).split j)).P := by
  change Subsingleton (Cyclic 0)
  exact Finite.card_le_one_iff_subsingleton.mp (cyclic_card 0).le

theorem two (hw : ∀ j, IsPGroup 2 (W j).P) (i : Indices s) :
    IsPGroup 2 (models s W r i).P := by
  rcases i with j | (j | j)
  · exact hw j
  · exact cyclic_two 0
  · exact cyclic_two r

theorem cost [Fintype S] [Fintype (chart s).I] :
    (∑ i, (finrank (ZMod 2) ((chart s).R i) : ℚ) * (models s W r i).b) =
      ∑ j, (f j : ℚ) * (W j).b := by
  symm
  refine Fintype.sum_of_injective (chart s).wild (chart s).wild.injective _ _ ?_ ?_
  · rintro (j | (j | j)) h
    · exact False.elim (h ⟨j,rfl⟩)
    · exact mul_zero _
    · exact mul_zero _
  · intro j
    rw [← wild_finrank s j]
    rfl

theorem chart_loss [Fintype S] [Fintype (Aux s)] :
    Loss (Fintype.card S + (n-1) + Fintype.card (Aux s))
      (resScalar (ZMod 2) (assignment s W r).r (assignment s W r).continuous) := by
  apply loss (chart s) (models s W r)
  change Fintype.card (S ⊕ Fin n ⊕ Aux s) ≤ _
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
  have := s.positive
  omega

end
end UnitDistance.Ihara.Sites
