module

public import UnitDistance.Ihara.High.Anchors
public import UnitDistance.BinaryTower.Polynomial

@[expose] public section

/-! The transition polynomial and the pole estimate use the same
filtration. Only the latter needs the fourth equation at scale L+2. -/
namespace UnitDistance.Ihara.High
open UnitDistance.BinaryTower.Slope (Weights series advance value inflate transition
  transition_mul transition_zero transition_first stage)
open PowerSeries
set_option autoImplicit false
noncomputable section

variable {R : Type*} [Ring R] [CharP R 2] {W : ℕ → AddSubgroup R}
    {x : ℕ → R} {L : ℕ}

theorem Anchors.construction {C : Cut} (h : Anchors C x L) (g : Weights W x)
    (h0 : W 0 = ⊤) (hn : W (L+1) = ⊥) :
    ∃ H : (PowerSeries R)ˣ,
      H.val * inflate (series (advance x)).val = (series x).val ∧
      coeff 0 H.val = 1 ∧ coeff 1 H.val = x 0 ∧
      (∀ b, stage L (L+1) < b → coeff b H.val = 0) ∧
      (∀ a b, C.a*a+slack C (L+2) L L < C.b*b → value (series x) a b = 0) := by
  exact ⟨transition x,transition_mul x,transition_zero x,transition_first x,
    fun _ hb => g.polynomial h0 hn hb,fun _ _ hb => h.pole_bound g hn hb⟩

end
end UnitDistance.Ihara.High
