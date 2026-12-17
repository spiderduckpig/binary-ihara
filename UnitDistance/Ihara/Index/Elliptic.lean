module

public import UnitDistance.Ihara.Index.Gonality
public import UnitDistance.Ihara.Genus.Simple
public import UnitDistance.Ihara.Genus.Chart

@[expose] public section

/-!
# Genus growth over the elliptic seed

With at least four marked split points per sheet, the three-function
bound forces the degree of each cover to be at most its genus. The
genus here is the dimension of the actual normalized chart quotient.
-/

namespace UnitDistance.Ihara.Index
open _root_.Ihara Six Sites Curve Module
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 3300
set_option maxRecDepth 3000

variable {S : Type} {f : S → ℕ}

section
variable {n g₀ : ℕ} (s : SeedData S f n g₀) [Fintype s.I]
    (M : ∀ i, Model (s.R i)) (hsplit : ∀ j, Subsingleton (M (s.split j)).P)
    (C : Cover (places s M) 2)

include hsplit in
/-- Bound the split points using the same principal-parts map that
computes the genus of the cover. -/
theorem split_bound {g : ℕ} (hg : finrank F (H1 (Genus.parameter s M C ⊥)) = g) :
    n * Nat.card C.G ≤ 3*g+3 := by
  obtain ⟨a,_,_,he⟩ := Genus.genus_index s M C
  let e := Genus.enumerate s M C
  let j := e.toEmbedding.trans (Genus.splitIndex s M C hsplit)
  let r := fun i => Genus.splitPoint s M C hsplit (e i)
  have hn : 0 < n * Nat.card C.G := Nat.mul_pos s.positive Nat.card_pos
  obtain ⟨hf,hq⟩ := Place.index_genus (Genus.pole s M C) (Genus.reciprocal s M C) he
    (r ⟨0,hn⟩)
  have hparts := (Place.parts (Genus.pole s M C) (Genus.reciprocal s M C) hf).genus.2
  refine gonality (Genus.pole s M C) (Genus.reciprocal s M C) he j r
    (fun i => Genus.splitSimple s M C hsplit (e i)) ?_
  exact hq.symm.trans (congrArg Int.ofNat (hparts.symm.trans hg))

include hsplit in
theorem cover_of_four (hn : 4 ≤ n) :
    ∃ g : ℕ, Nat.card C.G ≤ g ∧
      (g : ℚ) ≤ 1 + (Nat.card C.G : ℚ) *
        ((g₀ : ℚ) + (∑ i, (finrank (ZMod 2) (s.R i) : ℚ) * (M i).b)/2) ∧
      HasCurve g (n * Nat.card C.G) := by
  obtain ⟨g,_,hu,hw⟩ := Genus.bounds s M hsplit C
  have h := split_bound s M hsplit C hw.2.2.2.2.2.1
  have h' := Nat.mul_le_mul_right (Nat.card C.G) hn
  exact ⟨g,by omega,hu,Genus.Layer s M C,inferInstance,inferInstance,Genus.parameter s M C ⊥,hw⟩

end

/-- The genus grows with the degree over the five-point elliptic seed. -/
theorem chart_cover [Fintype S] (s : SeedData S f 5 0)
    (W : ∀ j, Model (s.R (s.wild j))) (r : ℕ) (C : Cover (assignment s W r) 2) :
    ∃ g : ℕ, Nat.card C.G ≤ g ∧
      (g : ℚ) ≤ 1 + (Nat.card C.G : ℚ) * ((∑ j, (f j : ℚ) * (W j).b)/2) ∧
      Curve.HasCurve g (5 * Nat.card C.G) := by
  let _ := Fintype.ofFinite (chart s).I
  obtain ⟨g,hl,hu,hc⟩ := cover_of_four (chart s) (models s W r) (Sites.split s W r) C (by decide)
  have hz (x : ℚ) : ((0 : ℕ) : ℚ) + x = x := by simp
  rw [Sites.cost s W r,hz] at hu
  exact ⟨g,hl,hu,hc⟩

end
end UnitDistance.Ihara.Index
