module

public import UnitDistance.Ihara.Eight.Signatures.Data
public import UnitDistance.Ihara.Eight.Raw.Data
public import UnitDistance.Ihara.Eight.Coordinate.Test
import UnitDistance.Ihara.Eight.Raw.Match

@[expose] public section

/-! Cancellation of the tests on every cyclic translate of the five raw templates. -/
namespace UnitDistance.Ihara.Eight
open Coordinate
set_option autoImplicit false
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 60000000

-- A template word can occur in a probe only if all its four-letter
-- blocks occur there. The finite check below ensures that the filter
-- keeps every possible middle block, including the short ones.
private def block : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,0,1,0
  | 0,0,1,1
  | 0,1,0,0
  | 0,1,0,6
  | 0,1,0,5
  | 0,1,0,4
  | 0,1,1,0
  | 0,1,1,1
  | 0,6,6,1
  | 0,5,5,6
  | 0,4,4,5
  | 1,0,0,1
  | 1,0,6,6
  | 1,0,5,5
  | 1,0,4,4
  | 1,1,0,0
  | 1,1,0,6
  | 1,1,0,5
  | 6,1,0,6
  | 6,6,1,1
  | 5,6,1,0
  | 5,6,1,1
  | 5,5,6,1
  | 4,5,6,1
  | 4,4,5,6 => true
  | _,_,_,_ => false

private def viable : List ℕ → Bool
  | a::b::c::d::w => block a b c d && viable (b::c::d::w)
  | _ => true

-- Cache the thirty surviving entries so that each large template
-- is filtered once. The following equality checks the entire cache.
private def reduced : ℕ → ℕ → List (List ℕ)
  | 0,0 => [[0,1,0,0,1],
      [1,0,0,1,0],
      [0,1,1,0,0],
      [1,0,0,1,1,1],
      [1,1,0,0,1,1]]
  | 0,1 => [[0,0,1,1,1],
      [1,0,0,1,1],
      [1,1,0,0,1]]
  | 4,3 => [[0,1,0,4,4,5,6,1],
      [1,0,4,4,5,6,1,0]]
  | 4,4 => [[1,0,4,4,5,6,1,1]]
  | 5,1 => [[0,0,1,0,5,5,6,1],
      [0,1,0,5,5,6,1,0],
      [0,0,1,1,0,5,5,6]]
  | 5,2 => [[0,1,0,5,5,6,1],
      [1,0,5,5,6,1,0],
      [0,1,1,0,5,5,6],
      [1,1,0,5,5,6,1,1],
      [0,1,0,0,1,0,5,5]]
  | 5,3 => [[1,0,5,5,6,1,1],
      [1,1,0,5,5,6,1]]
  | 6,0 => [[6,1,0,6,6,1],
      [0,0,1,0,6,6,1],
      [0,0,1,1,0,6,6]]
  | 6,1 => [[0,1,0,6,6,1],
      [0,1,1,0,6,6],
      [1,1,0,6,6,1,1],
      [0,1,0,0,1,0,6]]
  | 6,2 => [[1,0,6,6,1,1],
      [1,1,0,6,6,1]]
  | _,_ => []

private theorem filter_eq : ∀ s ∈ List.range 7, ∀ j ∈ List.range 5,
    (Raw.folded s j).filter viable = reduced s j := by decide +kernel

private theorem survives : ∀ i ∈ List.range 22, ∀ w ∈ probes i,
    ∀ j ∈ List.range (w.length+1), ∀ k ∈ List.range (w.length+1),
    viable ((w.drop j).take k) = true := by decide +kernel

private theorem keep_count (F : List (List ℕ)) {u : List ℕ} (hu : viable u = true) :
    (F.filter viable).count u = F.count u := by
  induction F with
  | nil => rfl
  | cons w F ih =>
    by_cases h : viable w = true
    · simp [List.count_cons,h,ih]
    · have ne : w ≠ u := fun e => h (by rw [e]; exact hu)
      simp [List.count_cons,h,ih,ne,Ne.symm ne]

private theorem keep {i : ℕ} (hi : i < 22) (F : List (List ℕ))
    (h : cancel (probes i) (F.filter viable) (degree i)) :
    cancel (probes i) F (degree i) := by
  intro w hw a ha b hb
  have he (v : List ℕ) (hv : v ∈ probes i) :
      part F (w.take a) (w.drop (degree i-b)) v =
        part (F.filter viable) (w.take a) (w.drop (degree i-b)) v := by
    unfold part
    split
    · rename_i hlen
      symm
      apply keep_count
      apply survives i (List.mem_range.mpr hi) v hv
      · apply List.mem_range.mpr
        omega
      · apply List.mem_range.mpr
        omega
    · rfl
  rw [List.map_congr_left he]
  exact h w hw a ha b hb

private theorem verified :
    ∀ s ∈ List.range 7, ∀ j ∈ List.range 5, ∀ i ∈ List.range 22,
      cancel (probes i) (reduced s j) (degree i) := by decide +kernel

/-- Each reading annihilates every two-sided translate of a raw template. -/
theorem probes_valid {i : ℕ} (hi : i < 22) :
    ∀ s < 7, ∀ j < 5, cancel (probes i) (Raw.folded s j) (degree i) := by
  intro s hs j hj
  apply keep hi
  rw [filter_eq s (List.mem_range.mpr hs) j (List.mem_range.mpr hj)]
  exact verified s (List.mem_range.mpr hs) j (List.mem_range.mpr hj)
    i (List.mem_range.mpr hi)

end UnitDistance.Ihara.Eight
