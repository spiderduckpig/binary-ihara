module

public import UnitDistance.BinaryTower.Moved
public import UnitDistance.BinaryTower.Whole

@[expose] public section

/-! The change of solution is a cocycle. Multiplication by the
appropriate power of the unramified generator makes it a homomorphism. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates.Cross
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section

variable {A G : Type*} [Ring A] [Group G] {Φ : A →+* A} {u : A} {N : ℕ}

theorem iterate_mul (Φ : A →+* A) (n : ℕ) (x y : A) :
    Φ^[n] (x*y) = Φ^[n] x * Φ^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_mul]

theorem fixed {r : ℕ → A} (ha : ∀ i, r i = Φ (r (i+1)))
    (hb : ∀ i, r (i+N) = r i) : Φ^[N] (r 0) = r 0 := by
  have he := shift_eq ha N
  have ht := hb 0
  rw [zero_add] at ht
  rw [ht] at he
  exact he.symm

theorem six {r : ℕ → A} (ha : ∀ i, r i = Φ (r (i+1)))
    (hu : Φ u = u) (hc : u*r 6 = r 0*u) : u*r 0 = Φ^[6] (r 0) * u := by
  have he := congrArg (Φ^[6]) hc
  have hh : Φ^[6] u = u := Function.iterate_fixed hu 6
  rwa [iterate_mul,iterate_mul,hh,← shift_eq ha] at he

theorem many {x : A} (hu : Φ u = u) (hx : u*x = Φ^[6] x * u) (n : ℕ) :
    u^n * x = Φ^[6*n] x * u^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := congrArg (Φ^[6*n]) hx
    rw [iterate_mul,iterate_mul,Function.iterate_fixed hu,
      ← Function.iterate_add_apply] at he
    rw [pow_succ',mul_assoc,ih,← mul_assoc,he,mul_assoc,Nat.mul_succ]

structure Clock (u : A) (n : G → ℕ) : Prop where
  one : u^(n 1) = 1
  mul : ∀ σ τ, u^(n (σ*τ)) = u^(n σ) * u^(n τ)

variable (Y : A) (α : G → A →+* A) (r : G → A)

theorem cocycle (hy : IsUnit Y) (ha : ∀ σ τ y, α (σ*τ) y = α σ (α τ y))
    (hr : ∀ σ, Y * r σ = α σ Y) (σ τ : G) :
    r (σ*τ) = r σ * α σ (r τ) := by
  apply hy.mul_left_cancel
  rw [hr,ha,← mul_assoc,hr,← map_mul,hr]

theorem representation (hy : IsUnit Y) (ha : ∀ σ τ y, α (σ*τ) y = α σ (α τ y))
    (h₁ : α 1 Y = Y) (hr : ∀ σ, Y * r σ = α σ Y)
    (n : G → ℕ) (hc : Clock u n) (hu : Φ u = u)
    (hs : ∀ τ, u * r τ = Φ^[6] (r τ) * u)
    (hp : ∀ σ τ, α σ (r τ) = Φ^[6 * n σ] (r τ)) :
    ∃ π : G →* A, ∀ σ, π σ = r σ * u^(n σ) := by
  have he : r 1 = 1 := hy.mul_left_cancel (by rw [hr,h₁,mul_one])
  refine ⟨⟨⟨fun σ => r σ * u^(n σ),by rw [hc.one,he,one_mul]⟩,?_⟩,fun _ => rfl⟩
  intro σ τ
  change r (σ*τ) * u^(n (σ*τ)) = (r σ * u^(n σ)) * (r τ * u^(n τ))
  rw [hc.mul,cocycle Y α r hy ha hr,hp,mul_assoc,mul_assoc,← mul_assoc (u^(n σ)),
    many hu (hs τ),mul_assoc]

end
end UnitDistance.BinaryTower.Slope.Coordinates.Cross
