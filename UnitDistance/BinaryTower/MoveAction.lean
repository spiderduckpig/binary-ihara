module

public import UnitDistance.BinaryTower.CloseAction
public import UnitDistance.BinaryTower.ScaleOrder
public import UnitDistance.BinaryTower.OrbitModel

@[expose] public section

/-! A lift of the coefficients and a faithful action on the splitting
field give an injection in the reverse direction on Galois groups.
The comparison homomorphism retains four powers of the parameter. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
set_option autoImplicit false
set_option maxHeartbeats 1090000
noncomputable section

open Polynomial
variable {A S : Type} [CommRing A] [CommRing S] [IsDomain S] [Algebra A S]
    {H : Type} [Group H] [Fintype H] [DecidableEq H]
    {u : H → S ≃+* S} {t : A}
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {G : Type} [Group G] {d : ℕ} {q : R[X]} {π : R}
local notation "m₁" => 4*d
local notation "m₂" => (4*d+4*d)

theorem Model.move (M : Model A S u t) (hd : 0 < d) (hπ : addVal R π = d)
    (v : G → R ≃+* R) (hv : ∀ g l a, v (g*l) a = v g (v l a))
    (hr : ∀ g a, q.IsRoot a → q.IsRoot (v g a))
    (hfaith : ∀ g, (∀ a, q.IsRoot a → v g a = a) → g = 1)
    {f : A →+* CutRing R m₂} (ht : f t = red m₂ π)
    (hf : ∀ g a, through m₂ (v g) (f a) = f a)
    (he : q.map (red m₂) = M.p.map f) {b : R} (hb : q.IsRoot b) :
    ∃ φ : S →+* CutRing R m₁, φ (algebraMap A S t) = red m₁ π ∧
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
  refine ⟨φ,ht',action_injection u v φ M.gen M.mul hv M.one ?_ hr hfaith
    (b:=b) ?_ hb (labels hp hs)⟩
  · intro g l c
    rw [M.fixed,RingHom.comp_apply,hc]
    have hh (z : CutRing R m₂) : through m₁ (v g) (k z) = k (through m₂ (v g) z) := by
      obtain ⟨x,rfl⟩ := red_surj _ z
      rfl
    rw [hh,hf]
  rw [RingHom.comp_apply,hb']
  rfl

end
end UnitDistance.BinaryTower.Ramification.Compare
