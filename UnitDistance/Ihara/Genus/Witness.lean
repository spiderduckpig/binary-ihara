module

public import UnitDistance.Ihara.Genus.Reciprocal
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# Distinct rational evaluations and the Čech genus of the cover

The full list of branches detects the reciprocal chart. The split
branches alone supply the marked evaluations. The index theorem then
computes the dimension of the normalized two-chart quotient.
-/
namespace UnitDistance.Ihara.Genus
open _root_.Ihara _root_.Ihara.asClosure Curve Six Sites Triangular
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 3300
set_option maxRecDepth 3000

variable {S : Type} {f : S → ℕ} {n g₀ : ℕ} (s : SeedData S f n g₀)
    (M : ∀ i, Model (s.R i)) (C : Cover (places s M) 2)

theorem separating : Line.Separating (parameter s M C ⊥) := by
  let _ := (realize_bot C).1.finite
  let _ := (realize_bot C).1.galois
  exact s.frame.separating.extend

abbrev SplitIndex := Σ _ : Fin n, Slot s M C

def enumerate : Fin (n * Nat.card C.G) ≃ SplitIndex s M C := by
  have h : Fintype.card (Slot s M C) = Nat.card C.G := by
    rw [← Nat.card_eq_fintype_card]
    exact (Subgroup.index_eq_card (⊥ : Subgroup C.G)).symm.trans Subgroup.index_bot
  refine (Fintype.equivFinOfCardEq ?_).symm
  rw [Fintype.card_sigma]
  simp [h]

variable (hsplit : ∀ j, Subsingleton (M (s.split j)).P)

def splitIndex (hsplit : ∀ j, Subsingleton (M (s.split j)).P) :
    SplitIndex s M C ↪ Mark s M C :=
  Function.Embedding.sigmaMap s.split (fun j =>
    let _ := hsplit j
    (C.splitBranches ⊥ (s.split j)).toEmbedding)

def splitPoint (hsplit : ∀ j, Subsingleton (M (s.split j)).P)
    (a : SplitIndex s M C) : (poles s M C (splitIndex s M C hsplit a)).Rational :=
  let _ := hsplit a.1
  rational s M C a.1 (C.splitBranches ⊥ (s.split a.1) a.2)

abbrev principal := (Place.read (poles s M C)).domRestrict (Curve.affine (parameter s M C ⊥))

include hsplit in
theorem witness {d : ℤ} (h : Euler (principal s M C) d) {g : ℕ} (he : d+1 = g) :
    Witness (parameter s M C ⊥) g (n * Nat.card C.G) := by
  let e := enumerate s M C
  let j := e.toEmbedding.trans (splitIndex s M C hsplit)
  have hn : 0 < n * Nat.card C.G := Nat.mul_pos s.positive Nat.card_pos
  exact Place.index_witness (pole s M C) (reciprocal s M C) h (separating s M C)
    hn j (fun a => splitPoint s M C hsplit (e a)) he

end
end UnitDistance.Ihara.Genus
