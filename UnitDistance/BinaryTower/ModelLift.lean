module

public import UnitDistance.BinaryTower.MoveAction

@[expose] public section

/-! Move a monic lift from the base valuation ring to the integral
roots and truncate after four powers of the base parameter. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
set_option autoImplicit false
set_option maxHeartbeats 1090000
noncomputable section

open Polynomial
variable {A S : Type} [CommRing A] [CommRing S] [IsDomain S] [Algebra A S]
    {H : Type} [Group H] [Fintype H] [DecidableEq H]
    {u : H → S ≃+* S} {t : A}
variable {D R : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {G : Type} [Group G] {d : ℕ} {p : D[X]} {π : D}
local notation "m₁" => 4*d
local notation "m₂" => (4*d+4*d)

theorem Model.choose_lift (M : Model A S u t) (f : A →+* CutRing D 8) :
    ∃ p : D[X], p.Monic ∧ 0 < p.natDegree ∧ p.map (red 8) = M.p.map f := by
  let : Nontrivial (CutRing D 8) :=
    (toResidue (R:=D) (show 1 ≤ 8 by decide)).domain_nontrivial
  obtain ⟨p,hp,hf⟩ := monic_lift M.monic f _ (red_surj _)
  refine ⟨p,hp,?_,hf⟩
  rw [← hp.natDegree_map (red 8),hf,M.monic.natDegree_map,
    ← M.monic.natDegree_map (algebraMap A S),M.split]
  unfold labelPoly
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simpa using Fintype.card_pos (α:=H)

theorem eight_digits (r : D →+* R) (hp : Irreducible π) (hd : addVal R (r π) = d) :
    ∃ F : CutRing D 8 →+* CutRing R m₂, ∀ z, F (red 8 z) = red m₂ (r z) := by
  have hz : red m₂ (r π ^ 8) = 0 := by
    rw [red_ord,addVal_pow,hd,nsmul_eq_mul]
    exact_mod_cast (show 4*d+4*d ≤ 8*d by omega)
  refine ⟨Ideal.Quotient.lift _ ((red m₂).comp r) ?_,fun _ => rfl⟩
  intro a ha
  rw [hp.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at ha
  obtain ⟨c,rfl⟩ := ha
  rw [RingHom.comp_apply,map_mul,map_pow,map_mul,hz,zero_mul]

variable [Algebra D R]
local notation "r₀" => algebraMap D R

theorem Model.transport (M : Model A S u t) {f : A →+* CutRing D 8}
    (hp : Irreducible π) (ht : f t = red 8 π) (he : p.map (red 8) = M.p.map f)
    (hd : 0 < d) (hπ : addVal R (r₀ π) = d)
    (v : G → R ≃+* R) (hv : ∀ g l a, v (g*l) a = v g (v l a))
    (hc : ∀ g a, v g (r₀ a) = r₀ a)
    (hfaith : ∀ g, (∀ a, (p.map r₀).IsRoot a → v g a = a) → g = 1)
    {b : R} (hb : (p.map r₀).IsRoot b) :
    ∃ φ : S →+* CutRing R m₁, φ (algebraMap A S t) = red m₁ (r₀ π) ∧
      ∃ j : G →* H, Function.Injective j ∧
        ∀ g a, through m₁ (v g) (φ a) = φ (u (j g) a) := by
  obtain ⟨F,hF⟩ := eight_digits r₀ hp hπ
  refine M.move hd hπ v hv (fun g _ => aut_root _ (hc g)) hfaith (f:=F.comp f) ?_ ?_ ?_ hb
  · rw [RingHom.comp_apply,ht,hF]
  · intro g a
    rw [RingHom.comp_apply]
    obtain ⟨c,hc'⟩ := red_surj _ (f a)
    rw [← hc',hF,through_red,hc]
  rw [← Polynomial.map_map,← he,Polynomial.map_map,Polynomial.map_map]
  exact congrArg (fun g => p.map g) (RingHom.ext fun a => (hF a).symm)

end
end UnitDistance.BinaryTower.Ramification.Compare
