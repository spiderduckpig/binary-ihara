module

public import UnitDistance.Ihara.Eight.Masks
public import UnitDistance.Ihara.Eight.Prices.A
public import UnitDistance.Ihara.Three.Masks.Flags

@[expose] public section

/-!
# The first delay at the terminal position

Shift a three-letter frame one position backward. Its last two letters
are the required consecutive generators, and their squares and bracket
are all available in the same frame.
-/

namespace UnitDistance.Ihara.Eight
open Three Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
    {F U : Flag K B} {T : Delays.Frame F} {x : Fin 8 → B}
    {a b c : B} {t : ℚ} {m : ℕ}

namespace Double

omit [Ring B] in
theorem shift (x : Fin 8 → B) (n i : ℕ) :
    seq x (n+1) (i+1) = seq x n i := by
  unfold seq
  apply congrArg x
  apply Fin.ext
  change (n+1+6*(i+1))%7 = (n+6*i)%7
  omega

theorem two [FiniteDimensional K B] (hf : Ranks.Filtered F) (hm : F m = ⊥) (ht : 0 < t)
    (h : Three.Symbols.Adapted T a b c) (hu : Valid F U) (hl : Left F U)
    (hb : b ∈ U 1) (hc : c ∈ U 1) :
    (1 - 1/Prices.A t) * Ranks.hilbert F t m ≤ sz F t m U := by
  let S : Finset ℕ := {1,2,4,5,8}
  let M : Finset (Finset ℕ) := S.image fun i => {i}
  have hs : S ⊆ range 12 := by unfold S; decide +kernel
  have hlead : ∀ u ∈ M, MaskFlags.Lead T U u := by
    intro u hu'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu'
    simp only [S,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact MaskFlags.single h 1 (by decide) hb
    · exact MaskFlags.single h 2 (by decide) hc
    · exact MaskFlags.single h 4 (by decide) (Masks.sq hu hl hb)
    · exact MaskFlags.single h 5 (by decide) (Masks.sq hu hl hc)
    · exact MaskFlags.single h 8 (by decide) (Masks.comm hu hl hc hb)
  have hp : (∏ i ∈ S, (1+t^T.w i)) = Prices.A t := by
    calc
      _ = ∏ i ∈ S, (1+t^Three.Symbols.degree i) := by
        refine prod_congr rfl fun i hi => ?_
        rw [h.weight i (mem_range.mp (hs hi))]
      _ = _ := by
        norm_num [S,Prices.A,Three.Symbols.degree]
        ring
  have hh := Three.count T M ht hf hm hu hl hlead
  rwa [MaskSums.singleton_sum T ht M (hs.trans h.initial) rfl,hp,frame_product T ht hf hm] at hh

theorem from_frame [FiniteDimensional K B] (hf : Ranks.Filtered F) (hm : F m = ⊥)
    (ht : 0 < t) (h : Three.Symbols.Adapted T a b c) :
    (1 - 1/Prices.A t) * Ranks.hilbert F t m ≤
      sz F t m (ideal F 1 b ⊔ ideal F 1 c) := by
  have hb : b ∈ F 1 := MaskFlags.slot_mem h 1 (by decide)
  have hc : c ∈ F 1 := MaskFlags.slot_mem h 2 (by decide)
  have hu := (valid_ideal hf hb).sup (valid_ideal hf hc)
  have hl : Left F (ideal F 1 b ⊔ ideal F 1 c) := fun hx hy =>
    Left.sup (U:=ideal F 1 b) (V:=ideal F 1 c) (left_ideal hf 1 b) (left_ideal hf 1 c) hx hy
  exact two hf hm ht h hu hl (Submodule.mem_sup_left (Masks.generator hf 1 b))
    (Submodule.mem_sup_right (Masks.generator hf 1 c))

end Double

theorem double_bound [FiniteDimensional K B] (hf : Ranks.Filtered F) (hm : F m = ⊥)
    (ht : 0 < t) (h3 : ∀ i, ∃ T : Delays.Frame F, Three.Symbols.Adapted T
      (seq x i 0) (seq x i 1) (seq x i 2)) (n : ℕ) :
    (1 - 1/Prices.A t) * Ranks.hilbert F t m ≤
      sz F t m (ideal F 1 (seq x n 0) ⊔ ideal F 1 (seq x n 1)) := by
  obtain ⟨_,h⟩ := h3 (n+1)
  rw [Double.shift x n 0,Double.shift x n 1] at h
  exact Double.from_frame hf hm ht h

end
end UnitDistance.Ihara.Eight
