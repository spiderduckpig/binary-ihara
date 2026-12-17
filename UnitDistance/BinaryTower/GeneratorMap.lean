module

public import UnitDistance.BinaryTower.NearRoots
public import Mathlib.Algebra.Polynomial.Lifts

@[expose] public section

/-! Extend a map on the coefficient ring over an integral generator
when its monic orbit polynomial vanishes at a chosen element. The
codomain can be a truncated ring with zero divisors. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
set_option autoImplicit false
set_option maxHeartbeats 1090000
noncomputable section

open Polynomial
variable {A S V I : Type} [CommRing A] [CommRing S] [IsDomain S]
    [Algebra A S] [CommRing V] [Fintype I]

theorem dvd_labels {x : I → S} (h : Function.Injective x) {p : S[X]}
    (hp : ∀ i, p.IsRoot (x i)) : labelPoly x ∣ p := by
  classical
  suffices hh : ∀ (s : Finset I) (q : S[X]), (∀ i ∈ s, q.IsRoot (x i)) →
      (∏ i ∈ s, (X-C (x i))) ∣ q from hh _ _ fun i _ => hp i
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro q hq
    obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr (hq i (mem_insert_self _ _))
    rw [prod_insert hi,hr]
    apply mul_dvd_mul_left
    apply ih
    intro j hj
    have hh : eval (x j) q = 0 := hq j (mem_insert_of_mem hj)
    rw [hr,eval_mul,eval_sub,eval_X,eval_C] at hh
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (h.ne (ne_of_mem_of_not_mem hj hi)))

theorem lift_generator {s : S} (hgen : Algebra.adjoin A {s} = ⊤)
    (hj : Function.Injective (algebraMap A S))
    {p : A[X]} (hm : p.Monic) {x : I → S}
    (he : p.map (algebraMap A S) = labelPoly x) (hi : Function.Injective x)
    (hc : ∀ q : A[X], aeval s q = 0 → ∀ i, aeval (x i) q = 0)
    {f : A →+* V} {b : V} (hb : (p.map f).IsRoot b) :
    ∃ φ : S →+* V, φ s = b ∧ ∀ a : A, φ (algebraMap A S a) = f a := by
  let r : A[X] →+* S := (aeval s).toRingHom
  let g := eval₂RingHom f b
  rw [Algebra.adjoin_singleton_eq_range_aeval,AlgHom.range_eq_top] at hgen
  have hr : Function.Surjective r := hgen
  have hk : RingHom.ker r ≤ RingHom.ker g := by
    intro q hq
    have hd : p ∣ q := by
      rw [← Polynomial.map_dvd_map _ hj hm,he]
      apply dvd_labels hi
      intro i
      rw [IsRoot,eval_map_algebraMap]
      exact hc q (RingHom.mem_ker.mp hq) i
    have hp : g p = 0 := by
      change eval₂ f b p = 0
      rw [← eval_map]; exact hb
    obtain ⟨a,rfl⟩ := hd
    rw [RingHom.mem_ker,map_mul,hp,zero_mul]
  choose ri hri using hr
  let φ := r.liftOfRightInverseAux ri hri g hk
  have hh (q : A[X]) : φ (aeval s q) = eval₂ f b q :=
    r.liftOfRightInverseAux_comp_apply ri hri g hk q
  refine ⟨φ,by simpa using hh X,fun a => by simpa using hh (C a)⟩

theorem monic_lift {p : A[X]} (hm : p.Monic) (f : A →+* V)
    [Nontrivial V] {R : Type} [CommRing R] (r : R →+* V) (hr : Function.Surjective r) :
    ∃ q : R[X], q.Monic ∧ q.map r = p.map f := by
  obtain ⟨q,hq,_,hmon⟩ := lifts_and_degree_eq_and_monic
    (mem_lifts_of_surjective hr (p.map f)) (hm.map f)
  exact ⟨q,hmon,hq⟩

end
end UnitDistance.BinaryTower.Ramification.Compare
