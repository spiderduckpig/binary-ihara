module

public import UnitDistance.BinaryTower.ModelLift

@[expose] public section

/-! Retain the action on coefficients in the comparison of orbit
polynomials. The strengthened form of MoveAction and ModelLift keeps
the prescribed map on all constants, hence on each unit digit. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
open Polynomial
variable {A S : Type} [CommRing A] [CommRing S] [IsDomain S] [Algebra A S]
    {H : Type} [Group H] [Fintype H] [DecidableEq H]
    {u : H → S ≃+* S} {t : A}
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {G : Type} [Group G] {d : ℕ} {q : R[X]} {π : R}
local notation "m₁" => 4*d
local notation "m₂" => (4*d+4*d)

theorem move (M : Model A S u t) (hd : 0 < d) (hπ : addVal R π = d)
    (v : G → R ≃+* R) (hv : ∀ g l a, v (g*l) a = v g (v l a))
    (hr : ∀ g a, q.IsRoot a → q.IsRoot (v g a))
    (hfaith : ∀ g, (∀ a, q.IsRoot a → v g a = a) → g = 1)
    {f : A →+* CutRing R m₂} (ht : f t = red m₂ π)
    (hf : ∀ g a, through m₂ (v g) (f a) = f a)
    (he : q.map (red m₂) = M.p.map f) {b : R} (hb : q.IsRoot b) :
    ∃ φ : S →+* CutRing R m₁, φ (algebraMap A S t) = red m₁ π ∧
      (∀ a, φ (algebraMap A S a) = dropTo (Nat.le_add_right m₁ m₁) (f a)) ∧
      ∃ j : G →* H, Function.Injective j ∧
        ∀ g a, through m₁ (v g) (φ a) = φ (u (j g) a) := by
  have hroot : (M.p.map f).IsRoot (red m₂ b) := by
    rw [← he,IsRoot,eval_map,eval₂_hom,show eval b q = 0 from hb,map_zero]
  obtain ⟨Φ,hb',hc⟩ := M.extend hroot
  let k := dropTo (R:=R) (Nat.le_add_right m₁ m₁)
  let φ := k.comp Φ
  have ht' : φ (algebraMap A S t) = red m₁ π := by
    rw [RingHom.comp_apply,hc,ht]
    rfl
  let a : H → S := fun g => u g M.s
  have hp : q.map (red m₂) = labelPoly (Φ ∘ a) := by
    rw [he,← label_map,show labelPoly a = M.p.map (algebraMap A S) from M.split.symm,
      Polynomial.map_map,show Φ.comp (algebraMap A S) = f from RingHom.ext hc]
  have hs (g : H) : off (k ∘ Φ ∘ a) g ≠ 0 := by
    intro h
    have hzero : φ (off a g) = 0 := (off_map φ a g).trans h
    have hn : φ ((algebraMap A S t)^3) = 0 := by
      obtain ⟨c,hc'⟩ := M.cube g
      rw [hc',map_mul,hzero,zero_mul]
    rw [map_pow,ht',← map_pow,red_ord,addVal_pow,hπ,nsmul_eq_mul] at hn
    have : 4*d ≤ 3*d := by exact_mod_cast hn
    omega
  refine ⟨φ,ht',fun a => congrArg k (hc a),action_injection u v φ M.gen M.mul hv M.one ?_ hr hfaith
    (b:=b) ?_ hb (labels hp hs)⟩
  · intro g l c
    rw [M.fixed,RingHom.comp_apply,hc]
    have hh (z : CutRing R m₂) : through m₁ (v g) (k z) = k (through m₂ (v g) z) := by
      obtain ⟨x,rfl⟩ := red_surj _ z
      rfl
    rw [hh,hf]
  rw [RingHom.comp_apply,hb']
  rfl


section
variable {D : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    {p : D[X]} {π' : D} [Algebra D R]
local notation "r₀" => algebraMap D R

theorem transport (M : Model A S u t) {f : A →+* CutRing D 8}
    (hp : Irreducible π') (ht : f t = red 8 π') (he : p.map (red 8) = M.p.map f)
    (hd : 0 < d) (hπ : addVal R (r₀ π') = d)
    (v : G → R ≃+* R) (hv : ∀ g l a, v (g*l) a = v g (v l a))
    (hc : ∀ g a, v g (r₀ a) = r₀ a)
    (hfaith : ∀ g, (∀ a, (p.map r₀).IsRoot a → v g a = a) → g = 1)
    {b : R} (hb : (p.map r₀).IsRoot b) :
    ∃ φ : S →+* CutRing R m₁, φ (algebraMap A S t) = red m₁ (r₀ π') ∧
      (∀ a b, f a = red 8 b → φ (algebraMap A S a) = red m₁ (r₀ b)) ∧
      ∃ j : G →* H, Function.Injective j ∧
        ∀ g a, through m₁ (v g) (φ a) = φ (u (j g) a) := by
  obtain ⟨F,hF⟩ := eight_digits r₀ hp hπ
  suffices gap : ∃ φ : S →+* CutRing R m₁, φ (algebraMap A S t) = red m₁ (r₀ π') ∧
      (∀ a, φ (algebraMap A S a) = dropTo (Nat.le_add_right m₁ m₁) (F (f a))) ∧
      ∃ j : G →* H, Function.Injective j ∧
        ∀ g a, through m₁ (v g) (φ a) = φ (u (j g) a) by
    obtain ⟨φ,h₁,h₂,h₃⟩ := gap
    refine ⟨φ,h₁,?_,h₃⟩
    intro a b heq
    rw [h₂,heq,hF,drop_red]
  refine move M hd hπ v hv (fun g _ => aut_root _ (hc g)) hfaith (f:=F.comp f) ?_ ?_ ?_ hb
  · rw [RingHom.comp_apply,ht,hF]
  · intro g a
    rw [RingHom.comp_apply]
    obtain ⟨c,hc'⟩ := red_surj _ (f a)
    rw [← hc',hF,through_red,hc]
  rw [← Polynomial.map_map,← he,Polynomial.map_map,Polynomial.map_map]
  exact congrArg (fun g => p.map g) (RingHom.ext fun a => (hF a).symm)

end

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
