module

public import Ihara.SeriesConstants
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

/-!
# One coefficient field for all binary local extensions

A finite extension of the constants gives a finite extension of the
Laurent series field. Embed that field into the fixed algebraic closure
first, then extend the embedding to the whole local model.
-/

namespace UnitDistance.Ihara.Sites
open _root_.Ihara LaurentSeries
noncomputable section
set_option autoImplicit false

/-- The same field is used regardless of residue degree or local precision. -/
def Universal : Type := AlgebraicClosure ((ZMod 2)⸨X⸩)

instance universalField : Field Universal :=
  inferInstanceAs (Field (AlgebraicClosure ((ZMod 2)⸨X⸩)))

instance universalChar : CharP Universal 2 := by
  let j := (algebraMap ((ZMod 2)⸨X⸩) (AlgebraicClosure ((ZMod 2)⸨X⸩))).comp
    (HahnSeries.C : ZMod 2 →+* (ZMod 2)⸨X⸩)
  exact charP_of_injective_ringHom j.injective 2

instance universalBase : Algebra (ZMod 2) Universal := ZMod.algebra _ 2

theorem embed (R E : Type) [Field R] [Finite R] [CharP R 2] [Field E]
    [Algebra R⸨X⸩ E] [FiniteDimensional R⸨X⸩ E] :
    Nonempty (E →+* Universal) := by
  letI := ZMod.algebra R 2
  letI := Laurent.constants (ZMod 2) R
  let := Laurent.finite_constants (ZMod 2) R
  let K := AlgebraicClosure ((ZMod 2)⸨X⸩)
  let j : R⸨X⸩ →ₐ[(ZMod 2)⸨X⸩] K := IsAlgClosed.lift
  letI : Algebra R⸨X⸩ K := j.toAlgebra
  exact ⟨(IsAlgClosed.lift : E →ₐ[R⸨X⸩] K).toRingHom⟩

end
end UnitDistance.Ihara.Sites
