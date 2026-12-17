module

public import UnitDistance.Ihara.SmoothModel

@[expose] public section

/-!
# Approximation at the ramified cubic

The lifted x-coordinate supplies every residue. The last translated
generator has value exactly that of the parameter. No change of the
ambient Laurent field is required.
-/
namespace UnitDistance.Ihara.Series
open Seed Polynomial Curve LaurentSeries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

theorem alpha_onto (r : Eight) : ∃ f : Polynomial k, aeval alpha f = r := by
  obtain ⟨f,h⟩ := AdjoinRoot.mk_surjective (g:=cubic) r
  exact ⟨f,(AdjoinRoot.aeval_eq f).trans h⟩

namespace CubicBranch
variable (b : CubicBranch alpha)

def placeMap : Unit → b.roots.baseField →+* Eight⸨X⸩ := fun _ => b.roots.baseField.val.toRingHom

def places (i : Unit) : Place b.roots.baseField := Series.place (b.placeMap i)

def pi : b.roots.baseField := ⟨b.roots.s,b.roots.translated_mem.2.2.2⟩

theorem red : Red b.x alpha := ⟨b.lift,b.lift_eq,b.residue⟩

theorem lift_residue (r : Eight) : ∃ z : Seed.rational b.x, Red z.val r := by
  obtain ⟨f,rfl⟩ := alpha_onto r
  refine ⟨aeval (gen b.x) f,?_⟩
  have h := (aeval_algHom_apply (Seed.rational b.x).val (gen b.x) f).symm
  change Red ((Seed.rational b.x).val _) _
  rw [h]
  exact b.red.polynomial f

theorem approx : Approx b.placeMap b.pi := by
  constructor
  · intro i
    change val Eight b.roots.s = _
    rw [b.uniformizer]
  · intro r
    obtain ⟨z,hz⟩ := b.lift_residue (r ())
    exact ⟨rationalIn b.roots.baseField z,fun i => by cases i; exact hz⟩

theorem onto [Algebra k b.roots.baseField] : Function.Surjective (Place.read b.places) :=
  b.approx.onto_parts

theorem criterion [Algebra k b.roots.baseField] (c : Residue.Block (Seed.rational b.x)) :
    Place.read b.places (b.roots.encode c) = 0 ↔ val Eight (b.roots.form c) ≤ 1 := by
  rw [Place.read_zero]
  exact ⟨fun h => h (),fun h _ => h⟩

end CubicBranch

end
end UnitDistance.Ihara.Series
