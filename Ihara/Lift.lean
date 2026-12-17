module

public import Ihara.Linear
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.LinearMap

@[expose] public section

/-!
# Testing an index inequality by finite systems

For a map A → B and a finite family of linearly parametrized requests in B,
count independent pairs (global solution, parameter). The source and target
may be infinite dimensional. An index lower bound of -c means that one
loses at most c dimensions of parameters. Kernel directions count in this
formulation, which saves one local condition when constants are restored.
-/

namespace Ihara

open Module LinearMap
noncomputable section
set_option autoImplicit false

variable {k A B : Type} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B]

abbrev Params (k : Type) (m : ℕ) := Fin m → k

@[simp] theorem dim_params (k : Type) [Field k] (m : ℕ) : finrank k (Params k m) = m := by
  simp [Params]

structure Matching {m : ℕ} (f : A →ₗ[k] B) (b : Params k m →ₗ[k] B) (c : ℕ) where
  n : ℕ
  enough : m ≤ n+c
  x : Params k n →ₗ[k] A
  y : Params k n →ₗ[k] Params k m
  agrees : ∀ w, f (x w) = b (y w)
  faithful : ∀ w, x w = 0 → y w = 0 → w = 0

def Loss (c : ℕ) (f : A →ₗ[k] B) : Prop :=
  ∀ m, ∀ b : Params k m →ₗ[k] B, Nonempty (Matching f b c)

namespace Loss

theorem surj (f : A →ₗ[k] B) (h : Function.Surjective f) : Loss 0 f := by
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (range_eq_top.mpr h)
  intro m b
  exact ⟨⟨m,le_rfl,s.comp b,LinearMap.id,fun w => LinearMap.congr_fun hs (b w),
    fun _ _ h0 => h0⟩⟩

theorem mono {f : A →ₗ[k] B} {c d : ℕ} (h : Loss c f) (hcd : c ≤ d) : Loss d f := by
  intro m b
  obtain ⟨u⟩ := h m b
  exact ⟨⟨u.n,u.enough.trans (Nat.add_le_add_left hcd _),u.x,u.y,u.agrees,u.faithful⟩⟩

/-- A test with injective prescribed data bounds its dimension if all
solutions come from a fixed finite space. -/
theorem dim_bound {f : A →ₗ[k] B} {c : ℕ} (h : Loss c f)
    {Z D : Type} [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    (b : Z →ₗ[k] B) (hb : Function.Injective b) (r : D →ₗ[k] A)
    (hold : ∀ x, f x ∈ LinearMap.range b → x ∈ LinearMap.range r) :
    finrank k Z ≤ finrank k D + c := by
  let e : Params k (finrank k Z) ≃ₗ[k] Z := LinearEquiv.ofFinrankEq _ _ (by simp)
  obtain ⟨u⟩ := h (finrank k Z) (b.comp e.toLinearMap)
  have hx : Function.Injective u.x := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro w hw
    have hw' := LinearMap.mem_ker.mp hw
    apply (Submodule.mem_bot k).mpr
    apply u.faithful w hw'
    apply e.injective
    apply hb
    rw [map_zero, map_zero]
    exact (u.agrees w).symm.trans (by rw [hw',map_zero])
  have hr : u.x.range ≤ r.range := by
    rintro _ ⟨w,rfl⟩
    exact hold _ ⟨e (u.y w), (u.agrees w).symm⟩
  have hi := (Submodule.finrank_mono hr).trans (LinearMap.finrank_range_le r)
  rw [LinearMap.finrank_range_of_inj hx,dim_params] at hi
  exact u.enough.trans (Nat.add_le_add_right hi _)

variable {A₁ A₂ B₁ B₂ : Type}
    [AddCommGroup A₁] [Module k A₁] [AddCommGroup A₂] [Module k A₂]
    [AddCommGroup B₁] [Module k B₁] [AddCommGroup B₂] [Module k B₂]

/-- Add the losses in a commutative ladder. Only the top quotient arrow
needs a section. The lower sequence need only be exact in the middle. -/
theorem extension (f : A →ₗ[k] B) {f₁ : A₁ →ₗ[k] B₁} {f₂ : A₂ →ₗ[k] B₂}
    {c₁ c₂ : ℕ} (h₁ : Loss c₁ f₁) (h₂ : Loss c₂ f₂)
    (i : A₁ →ₗ[k] A) (p : A →ₗ[k] A₂) (j : B₁ →ₗ[k] B) (q : B →ₗ[k] B₂)
    (hi : Function.Injective i) (hp : Function.Surjective p) (hj : Function.Injective j)
    (hpi : ∀ x, p (i x) = 0) (hq : q.ker ≤ j.range)
    (hl : ∀ x, f (i x) = j (f₁ x)) (hr : ∀ x, q (f x) = f₂ (p x)) :
    Loss (c₁+c₂) f := by
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (range_eq_top.mpr hp)
  have hps (x : A₂) : p (s x) = x := LinearMap.congr_fun hs x
  obtain ⟨l,hj'⟩ := j.exists_leftInverse_of_injective (ker_eq_bot.mpr hj)
  intro m b
  obtain ⟨u⟩ := h₂ m (q.comp b)
  let r := b.comp u.y - f.comp (s.comp u.x)
  have hres (w : Params k u.n) : j (l (r w)) = r w := by
    have hz : r w ∈ q.ker := by
      apply mem_ker.mpr
      change q (b (u.y w) - f (s (u.x w))) = 0
      rw [map_sub, hr, hps]
      exact sub_eq_zero.mpr (u.agrees w).symm
    obtain ⟨a,ha⟩ := hq hz
    rw [← ha, show l (j a) = a from LinearMap.congr_fun hj' a]
  obtain ⟨v⟩ := h₁ u.n (l.comp r)
  refine ⟨⟨v.n, by have := u.enough; have := v.enough; omega,
    i.comp v.x + s.comp (u.x.comp v.y), u.y.comp v.y, ?_, ?_⟩⟩
  · intro w
    change f (i (v.x w) + s (u.x (v.y w))) = b (u.y (v.y w))
    rw [map_add, hl, v.agrees, LinearMap.comp_apply, hres]
    exact sub_add_cancel _ _
  · intro w hx hy
    change i (v.x w) + s (u.x (v.y w)) = 0 at hx
    have hu := congrArg p hx
    rw [map_add, hpi, zero_add, hps, map_zero] at hu
    have he := u.faithful (v.y w) hu hy
    rw [he,map_zero,map_zero,add_zero] at hx
    exact v.faithful w (hi (hx.trans (map_zero i).symm)) he

end Loss
end
end Ihara
