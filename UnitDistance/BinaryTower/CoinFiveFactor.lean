module

public import UnitDistance.BinaryTower.CoinFiveInterpolate
public import UnitDistance.GroupAugmentation
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section

/-! Interpolation detects the actual group-algebra kernel. If the last
realization spans its algebra, the map sending each displayed element
to its quotient delta descends uniquely to an algebra homomorphism. -/
namespace UnitDistance.BinaryTower.CoinFive.Interpolate
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation
variable {M : Type} [Field M] {H U : Type} [Group H] [Group U]
    {R : ℕ → Type} [∀ i, Ring (R i)] [∀ i, Algebra M (R i)]
    {π : ∀ i, H →* R i} {q : H →* U} {m m' L : ℕ}

theorem coefficient {l : R m' →ₗ[M] M} (u : U)
    (hl : ∀ x, l (π m' x) = if q x = u then 1 else 0) (z : A M H) :
    l (MonoidAlgebra.lift M (R m') H (π m') z) = (induced M H q z).coeff u := by
  induction z using MonoidAlgebra.induction_on with
  | of x =>
    change l (MonoidAlgebra.lift M (R m') H (π m') (delta M x)) =
      (induced M H q (delta M x)).coeff u
    rw [induced_delta]
    simp [delta,hl,Finsupp.single_apply]
  | add x y hx hy => simp [map_add,hx,hy]
  | smul a x hx => simp [map_smul,hx]

theorem Closure.kernel [Finite U] (c : Closure M π m L) (hq : Function.Surjective q)
    (he : ∀ x y, π m x = π m y ↔ q x = q y)
    (hm : m*2^(Nat.card U) ≤ m') (hl : m' ≤ L) :
    LinearMap.ker (MonoidAlgebra.lift M (R m') H (π m')).toLinearMap ≤
      LinearMap.ker (induced M H q).toLinearMap := by
  intro z hz
  change MonoidAlgebra.lift M (R m') H (π m') z = 0 at hz
  change induced M H q z = 0
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro u
  obtain ⟨l,hu⟩ := c.pullback hq he hm hl (fun x => if x = u then 1 else 0)
  rw [← coefficient (π := π) (q := q) (l := l) u hu,hz,map_zero]
  rfl

theorem lift_onto (hs : Submodule.span M (Set.range (π m')) = ⊤) :
    Function.Surjective (MonoidAlgebra.lift M (R m') H (π m')) := by
  let t := (MonoidAlgebra.lift M (R m') H (π m')).toLinearMap
  apply (show LinearMap.range t = ⊤ → Function.Surjective t from LinearMap.range_eq_top.mp)
  apply top_unique
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact ⟨delta M x,by simp [t,delta]⟩

theorem Closure.factor [Finite U] (c : Closure M π m L) (hq : Function.Surjective q)
    (he : ∀ x y, π m x = π m y ↔ q x = q y)
    (hm : m*2^(Nat.card U) ≤ m') (hl : m' ≤ L)
    (hs : Submodule.span M (Set.range (π m')) = ⊤) :
    ∃! t : R m' →ₐ[M] A M U, ∀ x, t (π m' x) = delta M (q x) := by
  let p := MonoidAlgebra.lift M (R m') H (π m')
  let a := induced M H q
  have hp : Function.Surjective p := lift_onto (π := π) hs
  have hk : RingHom.ker p.toRingHom ≤ RingHom.ker a.toRingHom :=
    fun _ hz => c.kernel hq he hm hl hz
  let b := p.toRingHom.liftOfSurjective hp ⟨a.toRingHom,hk⟩
  have hb (z : A M H) : b (p z) = a z :=
    RingHom.liftOfRightInverse_comp_apply p.toRingHom _ _ _ _
  let t : R m' →ₐ[M] A M U :=
    { b with
      commutes' := fun r => by
        change b (algebraMap M (R m') r) = algebraMap M (A M U) r
        rw [← p.commutes,hb,a.commutes] }
  refine ⟨t,fun x => ?_,?_⟩
  · have h := hb (delta M x)
    rw [show p (delta M x) = π m' x by simp [p,delta],show a (delta M x) = _ from
      induced_delta M H q x] at h
    exact h
  intro t' ht'
  have hh : t'.comp p = a := by
    apply AlgHom.ext
    intro z
    induction z using MonoidAlgebra.induction_on with
    | of x =>
      change t' (p (delta M x)) = a (delta M x)
      rw [show p (delta M x) = π m' x by simp [p,delta],ht']
      exact (induced_delta M H q x).symm
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | smul c x hx => rw [map_smul,map_smul,hx]
  apply AlgHom.ext
  intro y
  obtain ⟨z,rfl⟩ := hp y
  exact (DFunLike.congr_fun hh z).trans (hb z).symm

end
end UnitDistance.BinaryTower.CoinFive.Interpolate
