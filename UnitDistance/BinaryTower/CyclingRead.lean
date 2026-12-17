module

public import UnitDistance.BinaryTower.CyclingDetect
public import UnitDistance.BinaryTower.CoinFiveFactor

@[expose] public section

/-! A single tangent root calibrates the entire compatible family. The specialization also preserves the clock. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
open Slope.Coordinates
variable {M K F' B : Type} [Field M] [Field K] [Field F'] [Algebra F' K] [Field B]
    [Algebra B M] [CharP M 2] [Algebra k M]
    {d r L : ℕ} {C : Cut} {e : PowerSeries k →+* K}
    {u : ℕ → D d C L (2^r) →+ k}

theorem read_family
    (hl : 0 < L) (hr : L < 2^r)
    (hu : Slope.Coordinates.Dual (fun n => (F d C L (2^r) n).toAddSubgroup)
      (alphabet d C L r) (d+1) u)
    (v : field F' e (alphabet d C L r) ((d+1)*2^r) →+* M)
    (H : Subgroup Gal(M/B)) (z : H → ℕ) (π : ∀ m, H →* Space M d C m r)
    (hc : Compatible L e (field F' e _ _).val.toRingHom v
      (fun σ : H => conjugated e v σ.val) z π) :
    let Y := v (coord F' e (by positivity : 0 < (d+1)*2^r)
      (period (unit_pow d C hl hr)) (u 0))
    ∀ m, 0 < m → m ≤ L → LinearTerm (fun σ : H => σ.val Y - Y) z (π m) := by
  intro Y
  let x := letters d C L (2^r)
  let : CharP (D d C L (2^r)) 2 := char d C _ hl
  have he : (level x (L+1)).toAddSubgroup = ⊥ := by
    rw [show level x (L+1) = ⊥ from terminal _ _ _ _]; rfl
  have hp := unit_pow d C hl hr
  have hs := seed B e (by positivity : 0 < (d+1)*2^r) (period hp) v
    (orb_weight x _) he hu (Nat.succ_pos d) (modulo_linear x (by positivity) hp)
  have top : LinearTerm (fun σ : H => σ.val Y - Y) z (π L) := by
    intro σ
    obtain ⟨b,hb,hπ⟩ := hc L hl le_rfl σ
    have ht : b - 1 - translate d C L r (σ.val Y - Y) ∈ layers M d C L r 2 := by
      have h := hs σ.val b hb
      have hx (i : Fin (d+1)) :
          orbit (2^r) x i.val = x i.castSucc := initial x _ i.isLt
      change b - 1 - (∑ i : Fin (d+1), (σ.val Y - Y)^(2^i.val) •
        coeR M _ (orbit (2^r) x i.val)) ∈ layers M d C L r 2 at h
      simp_rw [hx] at h
      exact h
    rw [hπ]
    exact add_clock ht _
  intro m hm hle
  obtain ⟨φ,hx,ht,hφ,_⟩ := reduction d C hm hle (by omega : m < 2^r)
  exact top.reduce φ hφ (fun σ =>
    (hc L hl le_rfl σ).restrict (hc m hm hle σ) φ hx ht)

end

end UnitDistance.BinaryTower.Presentation.Cycling
