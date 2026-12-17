module

public import UnitDistance.Ihara.Genus.Main
public import UnitDistance.Ihara.Sites.Chart

@[expose] public section

/-!
# The genus bound for the complete local prescription

Only the designated wild sites contribute to the upper bound. The
exponent of the auxiliary cyclic extension is arbitrary.
-/
namespace UnitDistance.Ihara.Genus
open _root_.Ihara Six Sites
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 3300
set_option maxRecDepth 3000

theorem chart_cover {S : Type} [Fintype S] {f : S → ℕ} {n g₀ : ℕ} (s : SeedData S f n g₀)
    (W : ∀ j, Model (s.R (s.wild j))) (r : ℕ) (C : Cover (assignment s W r) 2) :
    ∃ g : ℕ, 1 ≤ g ∧
      (g : ℚ) ≤ 1 + (Nat.card C.G : ℚ) * ((g₀ : ℚ) + (∑ j, (f j : ℚ) * (W j).b)/2) ∧
      Curve.HasCurve g (n * Nat.card C.G) := by
  let _ := Fintype.ofFinite (chart s).I
  obtain ⟨g,hl,hu,hc⟩ := cover (chart s) (models s W r) (Sites.split s W r) C
  rw [Sites.cost s W r] at hu
  exact ⟨g,hl,hu,hc⟩

end
end UnitDistance.Ihara.Genus
