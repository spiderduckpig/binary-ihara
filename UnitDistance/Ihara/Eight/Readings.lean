module

public import UnitDistance.Ihara.Eight.Readings.Basic
public import UnitDistance.Ihara.Eight.Raw

@[expose] public section

/-! Binary coefficient readings on the reversed Taylor presentation. -/
namespace UnitDistance.Ihara.Eight
set_option autoImplicit false

/-- The same tests work as soon as the projected equations through
degree eight are accounted for by the five templates. -/
theorem readings_of_cut {C : High.Cut} {N r : ℕ}
    (hc : 191*C.b ≤ 64*C.a) (hn : 8 ≤ N) (n : ℕ) :
    Symbols.Readings (Three.constraints 6 C N (2^r)) n :=
  readings_of_relation n (fun _ hp => Raw.relation_of_cut hc hn n hp)

theorem readings {N r : ℕ} (hn : 12 ≤ N) (n : ℕ) :
    Symbols.Readings (Three.constraints 6 cut N (2^r)) n :=
  readings_of_relation n (fun _ hp => Raw.relation (by omega) n hp)

end UnitDistance.Ihara.Eight
