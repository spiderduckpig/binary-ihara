module

public import UnitDistance.Ihara.Three.Symbols.Interface
public import UnitDistance.Ihara.Three.MaskData
public import UnitDistance.Ihara.Three.Ladder
public import UnitDistance.Ihara.Three.Size

@[expose] public section

/-! # Realization of the prescribed masks in the three graded left ideals -/

namespace UnitDistance.Ihara.Three.MaskFlags
open Finset Symbols MaskSums
open UnitDistance.BinaryTower.Bill (weight)
open UnitDistance.BinaryTower.Bill.PBW (order)
open UnitDistance.BinaryTower.DirectGrowth (mon)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k B : Type} [Field k] [Ring B] [Algebra k B]
    {F : Flag k B} {T : Delays.Frame F} {a b c : B}

def Lead (T : Delays.Frame F) (U : Flag k B) (u : Finset ℕ) : Prop :=
  ∃ z ∈ U (T.deg u), z - T.term u ∈ T.low u

theorem slot_mem (h : Adapted T a b c) (i : ℕ) (hi : i < 12) :
    slot a b c i ∈ F (degree i) := by
  rw [← h.fixed i hi, ← h.weight i hi]
  exact T.ladder.member i (h.mem i hi)

theorem single {U : Flag k B} (h : Adapted T a b c) (i : ℕ) (hi : i < 12)
    (hz : slot a b c i ∈ U (degree i)) : Lead T U {i} := by
  refine ⟨slot a b c i,?_,?_⟩
  · simpa only [Delays.Frame.deg,weight,sum_singleton,h.weight i hi] using hz
  · simp [Delays.Frame.term,mon,order,h.fixed i hi]

theorem generator (hf : Ranks.Filtered F) (d : ℕ) (x : B) : x ∈ ideal F d x d := by
  have h1 : (1 : B) ∈ F 0 := by rw [hf.whole]; trivial
  simpa only [one_mul,zero_add] using mul_mem_right F d x h1

theorem sq_mem {x : B} (hx : x ∈ F 1) : x^2 ∈ ideal F 1 x 2 := by
  rw [pow_two]
  exact mul_mem_right F 1 x hx

theorem left_pair (hf : Ranks.Filtered F) (a b : B) : Left F (pair F a b) :=
  fun hx hy => Left.sup (U:=ideal F 1 b) (V:=ideal F 2 (a^2))
    (left_ideal hf 1 b) (left_ideal hf 2 (a^2)) hx hy

theorem valid_pair (hf : Ranks.Filtered F) (ha : a^2 ∈ F 2) (hb : b ∈ F 1) :
    Valid F (pair F a b) :=
  (valid_ideal hf hb).sup (valid_ideal hf ha)

theorem z_mem (ha : a^2 ∈ F 2) (hb : b ∈ F 1) : Z a b ∈ pair F a b 3 :=
  Submodule.sub_mem _ (Submodule.mem_sup_right (mul_mem_right F 2 (a^2) hb))
    (Submodule.mem_sup_left (mul_mem_right F 1 b ha))

theorem w_mem (hf : Ranks.Filtered F) (ha : a^2 ∈ F 2) (hb : b ∈ F 1)
    (hz : Z a b ∈ F 3) : W a b ∈ pair F a b 4 := by
  have hu : Z a b ∈ pair F a b 3 := z_mem ha hb
  have hv : b * Z a b ∈ pair F a b 4 :=
    left_pair hf a b (i:=1) (j:=3) (x:=b) (y:=Z a b) hb hu
  have hw : Z a b * b ∈ pair F a b 4 := Submodule.mem_sup_left (mul_mem_right F 1 b hz)
  exact (pair F a b 4).sub_mem hv hw

theorem square_bracket (hf : Ranks.Filtered F) (hb : b^2 ∈ F 2)
    (hc : c ∈ F 1) (hc' : c^2 ∈ F 2) :
    bracket (c^2) (b^2) ∈ pair F b c 4 := by
  unfold bracket
  apply Submodule.sub_mem
  · exact Submodule.mem_sup_right (mul_mem_right F 2 (b^2) hc')
  rw [pow_two c, ← mul_assoc]
  exact Submodule.mem_sup_left (mul_mem_right F 1 c (hf.mul hb hc))

theorem single_lead (hf : Ranks.Filtered F) (h : Adapted T a b c) :
    ∀ u ∈ singleMasks, Lead T (ideal F 1 a) u := by
  intro u hu
  simp only [singleMasks,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact single h 0 (by decide) (generator hf 1 a)
  · exact single h 3 (by decide) (sq_mem (x:=a) (slot_mem h 0 (by decide)))

theorem pair_lead (hf : Ranks.Filtered F) (h : Adapted T a b c) :
    ∀ u ∈ pairMasks, Lead T (pair F a b) u := by
  have ha : a^2 ∈ F 2 := slot_mem h 3 (by decide)
  have hb : b ∈ F 1 := slot_mem h 1 (by decide)
  have hz : Z a b ∈ F 3 := slot_mem h 11 (by decide)
  intro u hu
  simp only [pairMasks,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact single h 1 (by decide) (Submodule.mem_sup_left (generator hf 1 b))
  · exact single h 4 (by decide) (Submodule.mem_sup_left (sq_mem hb))
  · exact single h 3 (by decide) (Submodule.mem_sup_right (generator hf 2 (a^2)))
  · exact single h 11 (by decide) (z_mem ha hb)
  · exact single h 9 (by decide) (w_mem hf ha hb hz)

theorem lift_pair {d : ℕ} {x : B} (hx : x ∈ pair F b c d) : x ∈ extended F a b c d :=
  Submodule.mem_sup_left hx

theorem bracket_mem (hc : c ∈ F 1) (hz : Z a b ∈ F 3) :
    bracket c (Z a b) ∈ extended F a b c 4 := by
  have hu : c * Z a b ∈ extended F a b c 4 := Submodule.mem_sup_right (mul_mem_right F 3 _ hc)
  have hv : Z a b * c ∈ extended F a b c 4 :=
    lift_pair (Submodule.mem_sup_left (mul_mem_right F 1 c hz))
  exact (extended F a b c 4).sub_mem hu hv

theorem extended_lead (hf : Ranks.Filtered F) (h : Adapted T a b c) :
    ∀ u ∈ extendedMasks, Lead T (extended F a b c) u := by
  have hb : b^2 ∈ F 2 := slot_mem h 4 (by decide)
  have hc : c ∈ F 1 := slot_mem h 2 (by decide)
  have hc' : c^2 ∈ F 2 := slot_mem h 5 (by decide)
  have hz : Z a b ∈ F 3 := slot_mem h 11 (by decide)
  intro u hu
  simp only [extendedMasks,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact single h 2 (by decide) (lift_pair (Submodule.mem_sup_left (generator hf 1 c)))
  · exact single h 5 (by decide) (lift_pair (Submodule.mem_sup_left (sq_mem hc)))
  · exact single h 4 (by decide) (lift_pair (Submodule.mem_sup_right (generator hf 2 (b^2))))
  · exact single h 6 (by decide) (lift_pair (z_mem hb hc))
  · exact single h 7 (by decide) (lift_pair (square_bracket hf hb hc hc'))
  · exact single h 11 (by decide) (Submodule.mem_sup_right (generator hf 3 (Z a b)))
  · exact single h 10 (by decide) (bracket_mem hc hz)

theorem valid_extended (hf : Ranks.Filtered F) (h : Adapted T a b c) :
    Valid F (extended F a b c) := by
  have hb : b^2 ∈ F 2 := slot_mem h 4 (by decide)
  have hc : c ∈ F 1 := slot_mem h 2 (by decide)
  have hz : Z a b ∈ F 3 := slot_mem h 11 (by decide)
  exact (valid_pair hf hb hc).sup (valid_ideal hf hz)

theorem left_extended (hf : Ranks.Filtered F) (a b c : B) : Left F (extended F a b c) :=
  fun hx hy => Left.sup (U:=pair F b c) (V:=ideal F 3 (Z a b))
    (left_pair hf b c) (left_ideal hf 3 (Z a b)) hx hy

end
end UnitDistance.Ihara.Three.MaskFlags
