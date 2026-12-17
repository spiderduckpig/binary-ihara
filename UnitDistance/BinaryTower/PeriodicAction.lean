module

public import UnitDistance.BinaryTower.PeriodicData

@[expose] public section

/-! The clock in a target ring implements the shift by six on the whole
inertia algebra once the identity holds on the periodic letters. -/
namespace UnitDistance.BinaryTower.Presentation
open Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

open Slope
namespace Periodic

variable {R : Type} [Ring R] [Algebra Presentation.k R]
    {I : Type} {z : I → R} {S : Type} [Ring S] {u : S}

theorem commute (hw : level z 0 = ⊤) (α β : R →+* S)
    (h : ∀ i, u * α (z i) = β (z i) * u) (a : R) :
    u * α a = β a * u := by
  have ha : a ∈ level z 0 := by rw [hw]; trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,hl,rfl⟩ := ha
    clear hl
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [Presentation.cons,map_mul,map_mul,← mul_assoc,h,mul_assoc,ih,mul_assoc]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,map_add,mul_add,add_mul,ha,hb]
  | smul c z _ hz =>
    rcases (by decide : ∀ c : Presentation.k, c=0 ∨ c=1) c with rfl|rfl
    · simp
    · rwa [one_smul]

variable {N L : ℕ} {C : Cut}
theorem action {D : ℕ → AddSubgroup R} {x : ℕ → R}
    (p : 0 < N) (hx : ∀ i, x (i+N) = x i) (h : Anchors C x L)
    (g : Weights D x) (hl : D (L+1) = ⊥) {v : R}
    (hv : ∀ i, v * x (i+6) = x i * v) :
    ∃ (φ : RingOf C L p →ₐ[Presentation.k] R) (τ : RingOf C L p →+* RingOf C L p),
      (∀ i, φ (symbol C L p i) = x i) ∧
      (∀ i, symbol C L p (i+6) = τ (symbol C L p i)) ∧
      ∀ a, v * φ (τ a) = φ a * v := by
  obtain ⟨φ,hφ⟩ := lift_to p hx h g hl
  obtain ⟨τ,hτ⟩ := rotation C L p 6
  refine ⟨φ,τ.toRingHom,hφ,fun i => (hτ i).symm,?_⟩
  apply commute (whole (rels C L p)) (φ.comp τ).toRingHom φ.toRingHom (u:=v)
  intro i
  rw [← at_fin]
  change v * φ (τ (symbol C L p i.val)) = φ (symbol C L p i.val) * v
  rw [hτ,hφ,hφ,hv]

end Periodic

end
end UnitDistance.BinaryTower.Presentation
