module

public import UnitDistance.Ihara.EulerIndex

@[expose] public section

/-!
# Transport of the Euler characteristic through local coordinates
-/
namespace UnitDistance.Ihara.Triangular
open Module LinearMap
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {k A B V W W' R : Type} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
  [AddCommGroup R] [Module k R] {n : ℤ}

theorem Euler.transfer {f : A →ₗ[k] W} (h : Euler f n) (g : B →ₗ[k] W')
    (a : A →ₗ[k] B) (ha : Function.Bijective a)
    (e : W ≃ₗ[k] W') (he : ∀ x, e (f x) = g (a x)) : Euler g n := by
  obtain ⟨q⟩ := transport f g a ha.2 e he
  have hk (x : A) : x ∈ ker f ↔ a x ∈ ker g := by
    rw [mem_ker,mem_ker,← he,map_eq_zero_iff _ e.injective]
  let u := (a.comp (ker f).subtype).codRestrict (ker g)
    (fun x => (hk _).mp x.property)
  have hu : Function.Bijective u := by
    refine ⟨fun x y hxy => Subtype.ext (ha.1 (congrArg Subtype.val hxy)),?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := ha.2 y
    exact ⟨⟨z,(hk z).mpr hy⟩,rfl⟩
  let b := LinearEquiv.ofBijective _ hu
  letI := h.kernel
  letI := h.coker
  exact ⟨FiniteDimensional.of_injective b.symm.toLinearMap b.symm.injective,
    FiniteDimensional.of_injective q.symm.toLinearMap q.symm.injective,
    by rw [← q.finrank_eq,← b.finrank_eq]; exact h.difference⟩

theorem Euler.lattice (p : V →ₗ[k] W) (m : V →ₗ[k] R) (s : V →ₗ[k] V)
    (d : A →ₗ[k] V) (a : A × A →ₗ[k] B) (g : B →ₗ[k] W') (q : V × V →ₗ[k] W')
    (ha : Function.Bijective a)
    (hp : Function.Surjective p) (hm : ∀ r, ∃ b, p b = 0 ∧ m b = r)
    (hq : Function.Surjective q)
    (h : ∀ x y, q (x,y) = 0 ↔ p (x+s y) = 0 ∧ m y = 0 ∧ p y = 0)
    (hd : ∀ x y, q (d x,d y) = g (a (x,y)))
    (old : Euler (p.comp d) n) [FiniteDimensional k R] :
    Euler g (2*n + finrank k R) := by
  obtain ⟨e,he⟩ := step_criterion p m s q hq hp hm h
  apply (euler_step _ ((p.comp s).comp d) (m.comp d) old).transfer g a ha e
  rintro ⟨x,y⟩
  exact (he (d x) (d y)).trans (hd x y)

end
end UnitDistance.Ihara.Triangular
