module

public import UnitDistance.BinaryTower.DirectCuts

@[expose] public section

/-! Rows for one choice of origin. Each of the f conjugates is
charged at this same rate. There is no local convergence assumption. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Masks

def admissible (l : List ℕ) (x : Row) : Bool :=
  let (i,r,d,M) := x
  decide (l[i]? = some d ∧ 0 < r ∧ d+r ≤ 11) &&
    M.all fun m =>
      (m.all fun j => decide (j < 55)) && decide m.Nodup &&
        decide ((m.map directPlan.degree).sum + d + r ≤ 11)

/-- Include the eighth-degree singleton discounts in the first period.
The nominal price still uses the entire series. -/
def directOriginal (C : Cut) : List ℕ :=
  2 :: (List.range C.period).filterMap fun n =>
    let k := 2^(n+1)
    let m := C.first k
    if C.b*m ≤ C.a*(k+1) ∧ ones m ≤ 8 then some (ones m) else none

def proper (C : Cut) (count : ℕ) (L : List Row) : Bool :=
  sorted 0 L && L.all (admissible (directOriginal C)) &&
    decide ((L.map fun x => x.2.2.2.length).sum = count)

theorem fits (l : List ℕ) (x : Row) (h : admissible l x = true) :
    Fits x.2.2.2 (Finset.range 55) := by
  rcases x with ⟨i,r,d,M⟩
  simp only [admissible, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro m hm j hj
  exact Finset.mem_range.mpr ((h.2 m hm).1.1 j hj)

def amount (f : ℕ) (C : Cut) (L : List Row) :=
  f * (tD^2 + C.total tD - directPlan.saving L)

theorem fits_row {C : Cut} {n : ℕ} {L : List Row} (h : proper C n L = true)
    {x : Row} (hx : x ∈ L) : Fits x.2.2.2 (Finset.range 55) := by
  simp only [proper, Bool.and_eq_true, List.all_eq_true] at h
  exact fits _ _ (h.1.2 x hx)

end UnitDistance.BinaryTower.DirectGrowth
