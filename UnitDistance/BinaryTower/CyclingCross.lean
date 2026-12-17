module

public import UnitDistance.BinaryTower.Cross
public import UnitDistance.BinaryTower.CyclingObserve

@[expose] public section

/-! The crossed solution representation has kernel stable under the full group. The clock compensates for the Galois action on every ratio, including those outside the index-two subgroup. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
open Slope.Coordinates Slope.Coordinates.Cross

variable {A P : Type} [Ring A] [Group P] {u : A} {f l : ℕ}
    {Φ : A →+* A}

theorem conjugate_power {t : ℕ → A} (ha : ∀ i, t i = Φ (t (i+1)))
    (hu : Φ u = u) (hc : u*t f = t 0*u) (n : ℕ) :
    u^n*t 0 = Φ^[f*n] (t 0)*u^n := by
  have hx : u*t 0 = Φ^[f] (t 0)*u := by
    have he := congrArg (Φ^[f]) hc
    rwa [iterate_mul,iterate_mul,Function.iterate_fixed hu,← shift_eq ha] at he
  induction n with
  | zero => simp
  | succ n ih =>
    have he := congrArg (Φ^[f*n]) hx
    rw [iterate_mul,iterate_mul,Function.iterate_fixed hu,
      ← Function.iterate_add_apply] at he
    rw [pow_succ',mul_assoc,ih,← mul_assoc,he,mul_assoc,Nat.mul_succ]

theorem pow_mod {a b : ℕ} (h : a ≡ b [MOD l]) (hu : u^l = 1) : u^a = u^b := by
  have he (m : ℕ) : u^m = u^(m%l) := by
    conv => lhs; arg 2; rw [← Nat.mod_add_div m l]
    rw [pow_add,pow_mul,hu,one_pow,mul_one]
  exact (he a).trans ((congrArg (fun j => u^j) (show a%l=b%l from h)).trans (he b).symm)

theorem crossed (H : Subgroup P) [H.Normal] (Y : A) (α : P → A →+* A)
    (b : P → A) (hy : IsUnit Y)
    (ha : ∀ σ τ y, α (σ*τ) y = α σ (α τ y)) (h₁ : α 1 Y = Y)
    (hb : ∀ σ, Y * b σ = α σ Y) (n : H → ℕ)
    (hu : u^l = 1) (hu' : ∀ σ, α σ u = u) (ho : n 1 = 0)
    (hm : ∀ σ τ, n (σ*τ) ≡ n σ + n τ [MOD l])
    (hn : ∀ σ τ, n (MulAut.conjNormal σ τ) = n τ)
    (ht : ∀ (σ : H) (τ : P), u^(n σ) * b τ = α σ.val (b τ) * u^(n σ)) :
    ∃ π : H →* A, (∀ σ, π σ = b σ * u^(n σ)) ∧
      ∀ (τ : P), IsUnit (b τ) ∧ ∀ σ : H,
        π (MulAut.conjNormal τ σ) * b τ = b τ * α τ (π σ) := by
  have he : b 1 = 1 := hy.mul_left_cancel (by rw [hb,h₁,mul_one])
  have hcy := cocycle Y α b hy ha hb
  have hi (τ : P) : IsUnit (b τ) := by
    have ht := (hy.unit⁻¹).isUnit.mul (hy.map (α τ))
    rw [← hb,← mul_assoc,show ↑(hy.unit⁻¹)*Y = (1:A) from hy.unit.inv_val,one_mul] at ht
    exact ht
  let π : H →* A := {
    toFun := fun σ => b σ * u^(n σ)
    map_one' := by rw [ho,pow_zero,mul_one]; exact he
    map_mul' := by
      intro σ τ
      rw [pow_mod (hm σ τ) hu,pow_add,Subgroup.coe_mul,hcy,mul_assoc,mul_assoc,
        ← mul_assoc (u^(n σ)),ht,mul_assoc] }
  refine ⟨π,fun _ => rfl,fun τ => ⟨hi τ,?_⟩⟩
  intro σ
  let z := MulAut.conjNormal τ σ
  have hz : z.val*τ = τ*σ.val := by
    change τ*σ.val*τ⁻¹*τ = _
    rw [mul_assoc,inv_mul_cancel,mul_one]
  change b z.val * u^(n z) * b τ = b τ * α τ (b σ.val * u^(n σ))
  have he' : n z = n σ := hn τ σ
  rw [mul_assoc,ht,← mul_assoc,← hcy,hz,hcy,he',mul_assoc,map_mul (α τ),map_pow,hu' τ]


end

end UnitDistance.BinaryTower.Presentation.Cycling
