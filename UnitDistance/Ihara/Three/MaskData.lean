module

public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! Singleton PBW masks for one letter and for two or three consecutive letters. -/

namespace UnitDistance.Ihara.Three.MaskSums
set_option autoImplicit false

def singleMasks : Finset (Finset ℕ) := {{0},{3}}

def pairMasks : Finset (Finset ℕ) := {{1},{4},{3},{11},{9}}

def extendedMasks : Finset (Finset ℕ) := {{2},{5},{4},{6},{7},{11},{10}}

end UnitDistance.Ihara.Three.MaskSums
