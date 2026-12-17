module

public import UnitDistance.Ihara.Higher.Covers
public import UnitDistance.Ihara.Higher.Limit

@[expose] public section

/-!
# A local criterion for the binary Ihara constant

The geometry enters via a number of split points per sheet and a
genus estimate. The local models may vary with the stopping threshold.
-/
namespace UnitDistance.Ihara.Higher
open Six
open _root_.Ihara (Cover)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 750000

variable {k S : Type} [Field k] [Algebra (ZMod 2) k] [CharP k 2]
    {f : S → ℕ} [Fintype S] {n g₀ : ℕ} (s : SeedData S f n g₀)

def slope (f : S → ℕ) (b : S → ℚ) (g₀ : ℕ) : ℚ :=
  (g₀:ℚ) + (∑ j, (f j : ℚ) * b j)/2

def Geometry : Prop :=
  ∀ (W : ∀ j, Sites.Model (s.R (s.wild j))) (r : ℕ)
    (C : Cover (Sites.assignment s W r) 2),
    ∃ g : ℕ, Nat.card C.G ≤ g ∧
      (g : ℚ) ≤ 1 + (Nat.card C.G : ℚ) * slope f (fun j => (W j).b) g₀ ∧
      Curve.HasCurve g (n * Nat.card C.G)

theorem layers (hg : Geometry s) {n₀ : ℕ} {t : ℚ} (ht : 0 < t) (ht' : t < 1) (b gain : S → ℚ)
    (hs : 1 + (Fintype.card S + (n-1) : ℕ) * t ≤ ∑ i, gain i)
    (hw : ∀ N : ℕ, n₀ ≤ N → ∃ m, N ≤ m ∧
      ∀ j, LocalData k (s.R (s.wild j)) N m t (b j) (gain j)) :
    Layers n (slope f b g₀) := by
  intro u
  let N := max u n₀
  obtain ⟨m,hm,hW⟩ := hw N (le_max_right _ _)
  obtain ⟨W,hcost,C,hC⟩ := covers s hm ht ht' b gain hs hW
  obtain ⟨g,hl,hu,hw⟩ := hg W (N+1) C
  rw [show (fun j => (W j).b) = b from funext hcost] at hu
  have hd := (le_max_left u n₀).trans hC.le
  exact ⟨Nat.card C.G,g,hd,hl,hu,hw⟩

theorem asymptotic (hg : Geometry s) {n₀ : ℕ} {t : ℚ} (ht : 0 < t) (ht' : t < 1) (b gain : S → ℚ)
    (hs : 1 + (Fintype.card S + (n-1) : ℕ) * t ≤ ∑ i, gain i)
    (hp : 0 < slope f b g₀)
    (hw : ∀ N : ℕ, n₀ ≤ N → ∃ m, N ≤ m ∧
      ∀ j, LocalData k (s.R (s.wild j)) N m t (b j) (gain j)) :
    ((((n:ℚ) / slope f b g₀ : ℚ) : ℝ) : EReal) ≤ Curve.ihara :=
  lower hp (layers s hg ht ht' b gain hs hw)

end
end UnitDistance.Ihara.Higher
