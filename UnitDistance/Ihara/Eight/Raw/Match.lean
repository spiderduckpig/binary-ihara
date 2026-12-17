module

public import UnitDistance.Ihara.Eight.Raw.Shape
public import UnitDistance.Ihara.Eight.Raw.Index
public import UnitDistance.Ihara.Three.Presentation
import UnitDistance.Ihara.Eight.Raw.Memo

@[expose] public section

/-! Link the five data lists to the exact coefficient requests.
The raw coefficient indices count upward from zero. The lists use
reversed words and distances below the top index. -/

namespace UnitDistance.Ihara.Eight.Raw
open UnitDistance.BinaryTower
open Trace.Raw.Code (letters)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option Elab.async false
set_option maxHeartbeats 12000000

def dist (j w : ℕ) := ((letters w).map fun i => 8+j-i).reverse

def query (j : ℕ) := memo.get (2^(8+j)) (2^8*Three.num j) 8

private theorem match_all :
    ∀ j ∈ List.range 5, 2^8*Three.num j < 2^32 ∧
      (query j).map (List.map (dist j)) = some (words j) ∧
      ∀ w ∈ (query j).getD [], ∀ i ∈ letters w, i ≤ 8+j := by
  decide +kernel

theorem matched {j : ℕ} (hj : j < 5) :
    2^8*Three.num j < 2^32 ∧ ∃ p, query j = some p ∧
      p.map (dist j) = words j ∧ ∀ w ∈ p, ∀ i ∈ letters w, i ≤ 8+j := by
  obtain ⟨hb,ht,hi⟩ := match_all j (List.mem_range.mpr hj)
  obtain ⟨p,hp,he⟩ := Option.map_eq_some_iff.mp ht
  rw [hp] at hi
  exact ⟨hb,p,hp,he,hi⟩

end UnitDistance.Ihara.Eight.Raw
