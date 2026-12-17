module

public import UnitDistance.BinaryTower.GeneratorMap

@[expose] public section

/-! Integral orbit data used in the comparison. A single divisibility
condition is enough to control separation at every degree. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
set_option autoImplicit false
set_option maxHeartbeats 1090000
noncomputable section

open Polynomial
variable {A S : Type} [CommRing A] [CommRing S] [IsDomain S] [Algebra A S]
    {H : Type} [Group H] [Fintype H] [DecidableEq H]
    {u : H → S ≃+* S} {t : A}

structure Model (A S : Type) [CommRing A] [CommRing S] [IsDomain S] [Algebra A S]
    {H : Type} [Group H] [Fintype H] [DecidableEq H] (u : H → S ≃+* S) (t : A) where
  s : S
  p : A[X]
  monic : p.Monic
  split : p.map (algebraMap A S) = labelPoly (fun g => u g s)
  cube : ∀ g, off (fun g => u g s) g ∣ (algebraMap A S t)^3
  gen : Algebra.adjoin A {s} = ⊤
  inj : Function.Injective (fun g => u g s)
  base : Function.Injective (algebraMap A S)
  fixed : ∀ g a, u g (algebraMap A S a) = algebraMap A S a
  mul : ∀ g h a, u (g*h) a = u g (u h a)
  one : ∀ a, u 1 a = a

theorem aut_root {D R : Type} [CommRing D] [CommRing R] [Algebra D R]
    (v : R ≃+* R) (hfix : ∀ a, v (algebraMap D R a) = algebraMap D R a)
    {p : D[X]} {b : R} (h : (p.map (algebraMap D R)).IsRoot b) :
    (p.map (algebraMap D R)).IsRoot (v b) := by
  have he : v.toRingHom.comp (algebraMap D R) = algebraMap D R := RingHom.ext hfix
  rw [IsRoot,eval_map] at h ⊢
  have hh := hom_eval₂ p (algebraMap D R) v.toRingHom b
  rw [he,h,map_zero] at hh
  exact hh.symm

theorem Model.extend (M : Model A S u t) {V : Type} [CommRing V] {f : A →+* V} {b : V}
    (hb : (M.p.map f).IsRoot b) :
    ∃ φ : S →+* V, φ M.s = b ∧ ∀ a : A, φ (algebraMap A S a) = f a := by
  refine lift_generator M.gen M.base M.monic M.split M.inj ?_ hb
  intro q hq g
  rw [← eval_map_algebraMap] at hq ⊢
  exact aut_root _ (M.fixed g) hq

end
end UnitDistance.BinaryTower.Ramification.Compare
