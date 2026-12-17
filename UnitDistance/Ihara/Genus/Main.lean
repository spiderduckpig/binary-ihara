module

public import UnitDistance.Ihara.Genus.Transfer

@[expose] public section

/-!
# Genus and split points on a binary cover

The two integral affine frames give the same Euler index on the actual
principal parts of the cover. The sum of their corrections, computed by
local duality, is therefore twice the genus correction. This retains the
rational normalized trace bounds without rounding at the wild places.
-/
namespace UnitDistance.Ihara.Genus
open _root_.Ihara _root_.Ihara.asClosure Curve Six Sites Triangular Module
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 3300
set_option maxRecDepth 3000

variable {S : Type} {f : S → ℕ} {n g₀ : ℕ} (s : SeedData S f n g₀) [Fintype s.I]
    (M : ∀ i, Model (s.R i))

theorem balance {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    {p : U →ₗ[F] V} {m d : ℕ} {a b : ℤ} {c : ℚ}
    (hm : m = d) (hn : 0 ≤ a+b) (hc : ((a+b : ℤ) : ℚ) ≤ (m : ℚ) * c)
    (he : Euler p (m * (g₀ : ℤ) + a)) (he' : Euler p (m * (g₀ : ℤ) + b)) :
    ∃ a : ℤ, 0 ≤ a ∧ 2 * (a : ℚ) ≤ (d : ℚ) * c ∧ Euler p (d * (g₀ : ℤ) + a) := by
  have hab : a = b := add_left_cancel (unique he he')
  subst b
  subst d
  rw [Int.cast_add,← two_mul] at hc
  exact ⟨a,by omega,hc,he⟩

theorem frame_index (C : Cover (places s M) 2) {J : Type} [Fintype J] (A : Frames C ⊥ J) :
    ∃ a : ℤ, 0 ≤ a ∧ 2 * (a : ℚ) ≤ (Nat.card C.G : ℚ) * cost s M ∧
      Euler (principal s M C) (Nat.card C.G * (g₀ : ℤ) + a) := by
  obtain ⟨a,b,ha,hb,hn,hc⟩ := total_cost s M C A
  have hcard : Fintype.card J = Nat.card C.G := A.card.trans Subgroup.index_bot
  exact balance (p:=principal s M C) (a:=a) (b:=b) hcard hn hc
    (actualEuler s M C A.left (a:=a) ha) (actualEuler s M C A.right (a:=b) hb)

theorem genus_index (C : Cover (places s M) 2) :
    ∃ a : ℤ, 0 ≤ a ∧ 2 * (a : ℚ) ≤ (Nat.card C.G : ℚ) * cost s M ∧
      Euler (principal s M C) (Nat.card C.G * (g₀ : ℤ) + a) := by
  let _ := fraction s
  let _ := closed s
  obtain ⟨J,t,⟨A⟩⟩ := frames C
  exact frame_index s M C A

/-- The extension field itself, with the pullback of the seed parameter,
has the required normalized charts and at least `n` marked points per sheet. -/
theorem bounds (hsplit : ∀ j, Subsingleton (M (s.split j)).P)
    (C : Cover (places s M) 2) :
    ∃ g : ℕ, 1 + Nat.card C.G * g₀ ≤ g ∧
      (g : ℚ) ≤ 1 + (Nat.card C.G : ℚ) * ((g₀ : ℚ) + cost s M / 2) ∧
      Witness (parameter s M C ⊥) g (n * Nat.card C.G) := by
  obtain ⟨a,ha,hc,he⟩ := genus_index s M C
  let g := Nat.card C.G * g₀ + a.toNat + 1
  have hg : (Nat.card C.G : ℤ) * g₀ + a + 1 = (g : ℤ) := by
    unfold g
    push_cast
    rw [Int.toNat_of_nonneg ha]
  refine ⟨g,by unfold g; omega,?_,witness s M C hsplit he hg⟩
  have hr := congrArg (Int.cast (R:=ℚ)) hg
  push_cast at hr
  linarith only [hc,hr]

/-- A finite cover gives a genuine curve with the stated genus and
point bounds. The only local costs are the model trace bounds. -/
theorem cover (hsplit : ∀ j, Subsingleton (M (s.split j)).P)
    (C : Cover (places s M) 2) :
    ∃ g : ℕ, 1 ≤ g ∧
      (g : ℚ) ≤ 1 + (Nat.card C.G : ℚ) *
        ((g₀ : ℚ) + (∑ i, (finrank (ZMod 2) (s.R i) : ℚ) * (M i).b)/2) ∧
      Curve.HasCurve g (n * Nat.card C.G) := by
  obtain ⟨g,hl,hu,hw⟩ := bounds s M hsplit C
  exact ⟨g,by omega,hu,Layer s M C,inferInstance,inferInstance,parameter s M C ⊥,hw⟩

end
end UnitDistance.Ihara.Genus
