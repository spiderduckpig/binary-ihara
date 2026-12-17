module

public import UnitDistance.Ihara.Triangular
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

/-!
# Applying the principal-parts recurrence to local integral lattices

If the last coefficient of a quadratic element has to lie in a smaller
lattice than the usual integral lattice, their quotient is the extra
summand in the genus calculation. The shift of the first coefficient
can be arbitrary. No lift of it to a global element is used.
-/

namespace UnitDistance.Ihara.Triangular
open Module LinearMap Submodule
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {k A A' V W W' R : Type} [Field k]
  [AddCommGroup A] [Module k A] [AddCommGroup A'] [Module k A']
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup W'] [Module k W'] [AddCommGroup R] [Module k R]

theorem same_quotient (p : V →ₗ[k] W) (q : V →ₗ[k] W')
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (he : ∀ z, p z = 0 ↔ q z = 0) :
    ∃ e : W ≃ₗ[k] W', ∀ z, e (p z) = q z := by
  have h : ker p = ker q := by ext z; exact he z
  let ep := p.quotKerEquivOfSurjective hp
  let eq := q.quotKerEquivOfSurjective hq
  refine ⟨ep.symm.trans ((Submodule.quotEquivOfEq _ _ h).trans eq),?_⟩
  intro z
  have hz : ep.symm (p z) = (ker p).mkQ z := by
    apply ep.injective
    rw [ep.apply_symm_apply]
    rfl
  simp only [LinearEquiv.trans_apply,hz]
  rfl

theorem transport (f : A →ₗ[k] W) (g : A' →ₗ[k] W')
    (a : A →ₗ[k] A') (ha : Function.Surjective a)
    (e : W ≃ₗ[k] W') (he : ∀ x, e (f x) = g (a x)) :
    Nonempty (Q f ≃ₗ[k] Q g) := by
  let q := (LinearMap.range g).mkQ.comp e.toLinearMap
  have h : Function.Surjective q := (LinearMap.range g).mkQ_surjective.comp e.surjective
  suffices ∀ z, (LinearMap.range f).mkQ z = 0 ↔ q z = 0 by
    obtain ⟨u,_⟩ := same_quotient _ q (LinearMap.range f).mkQ_surjective h this
    exact ⟨u⟩
  intro z
  change (LinearMap.range f).mkQ z = 0 ↔ (LinearMap.range g).mkQ (e z) = 0
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
    Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨a x,(he x).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := ha y
    exact ⟨x,e.injective ((he x).trans hy)⟩

/- p extracts principal parts, m records the additional obstruction and
s adjusts the constant coefficient using the linear coefficient. -/
variable (p : V →ₗ[k] W) (m : V →ₗ[k] R) (s : V →ₗ[k] V)

theorem onto_step (hp : Function.Surjective p)
    (hm : ∀ r, ∃ b, p b = 0 ∧ m b = r) :
    Function.Surjective (step p (p.comp s) m) := by
  rintro ⟨⟨x,r⟩,y⟩
  obtain ⟨c,hc⟩ := hp y
  obtain ⟨b,hb,hb'⟩ := hm (r-m c)
  obtain ⟨a,ha⟩ := hp (x-p (s (b+c)))
  refine ⟨(a,b+c),?_⟩
  change ((p a + p (s (b+c)),m (b+c)),p (b+c)) = ((x,r),y)
  rw [ha,sub_add_cancel,map_add,hb',sub_add_cancel,map_add,hb,hc,zero_add]

theorem step_criterion (q : V × V →ₗ[k] W') (hq : Function.Surjective q)
    (hp : Function.Surjective p) (hm : ∀ r, ∃ b, p b = 0 ∧ m b = r)
    (h : ∀ a b, q (a,b) = 0 ↔ p (a+s b) = 0 ∧ m b = 0 ∧ p b = 0) :
    ∃ e : ((W × R) × W) ≃ₗ[k] W', ∀ a b, e ((p a+p (s b),m b),p b) = q (a,b) := by
  have he (z : V × V) : step p (p.comp s) m z = 0 ↔ q z = 0 := by
    obtain ⟨a,b⟩ := z
    rw [h,map_add]
    change ((p a+p (s b),m b),p b) = ((0,0),0) ↔ _
    rw [Prod.mk.injEq,Prod.mk.injEq,and_assoc]
  obtain ⟨e,he'⟩ := same_quotient _ q (onto_step p m s hp hm) hq he
  exact ⟨e,fun a b => he' (a,b)⟩

variable (d : A →ₗ[k] V) (a : A × A →ₗ[k] A') (g : A' →ₗ[k] W') (q : V × V →ₗ[k] W')

theorem lattice_index
    (ha : Function.Surjective a)
    (hp : Function.Surjective p) (hm : ∀ r, ∃ b, p b = 0 ∧ m b = r)
    (hq : Function.Surjective q)
    (h : ∀ x y, q (x,y) = 0 ↔ p (x+s y) = 0 ∧ m y = 0 ∧ p y = 0)
    (hd : ∀ x y, q (d x,d y) = g (a (x,y)))
    (hc : ∀ x y, g (a (x,y)) = 0 → y = 0)
    [FiniteDimensional k (Q (p.comp d))] [FiniteDimensional k R]
    [FiniteDimensional k (ker (p.comp d))] :
    FiniteDimensional k (Q g) ∧
    finrank k (Q g) + finrank k (ker (p.comp d)) =
      2 * finrank k (Q (p.comp d)) + finrank k R := by
  obtain ⟨e,he⟩ := step_criterion p m s q hq hp hm h
  let f := p.comp d
  let l := (p.comp s).comp d
  let r := m.comp d
  have hstep (z : A × A) : e (step f l r z) = g (a z) :=
    (he (d z.1) (d z.2)).trans (hd z.1 z.2)
  have hc' (x y : A) (h0 : step f l r (x,y) = 0) : y = 0 := by
    apply hc x y
    rw [← hstep,h0,map_zero]
  obtain ⟨ef⟩ := transport _ _ _ ha _ hstep
  obtain ⟨hf,heq⟩ := index_formula f l r hc'
  letI := hf
  exact ⟨FiniteDimensional.of_injective ef.symm.toLinearMap ef.symm.injective,
    by rw [← ef.finrank_eq]; exact heq⟩

end
end UnitDistance.Ihara.Triangular
