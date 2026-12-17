module

public import UnitDistance.Ihara.Higher.Budget
public import UnitDistance.Ihara.Higher.Auxiliary
public import UnitDistance.Ihara.Index.Transfer

@[expose] public section

/-!
# Surplus of local derivations

The wild estimate is stated for every augmented map into an algebra
with a finite multiplicative filtration. The global envelope supplies
such a map at each site, without any injectivity hypothesis.
-/
namespace UnitDistance.Ihara.Higher
open Module GroupAugmentation
open _root_.Ihara
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 450000

variable {k : Type} [Field k]

def Supplies {P : Type} [Group P] (M : Model k P) (N m : ℕ) (t gain : ℚ) : Prop :=
  ∀ (B : Type) [Ring B] [Algebra k B] [FiniteDimensional k B]
    (φ : M.R →ₐ[k] B) (ε : B →ₐ[k] k) (F : ℕ → Submodule k B),
    Ranks.Filtered F → F m = ⊥ → F N = ⊥ →
    (∀ b, b ∈ F 1 ↔ ε b = 0) → (∀ a, ε (φ a) = M.ε a) →
    gain * Ranks.hilbert F t m ≤ mass t m (fun n => (finrank k (Fox.Der M.ε φ F n) : ℚ))

namespace Envelope

variable {Γ I : Type} [Group Γ] [TopologicalSpace Γ]
    {P : I → Type} [∀ i, Group (P i)] {T : Places Γ P}
    (C : Cover T 2) (M : ∀ i, Model k (P i))
    [Algebra (ZMod 2) k] {N m r : ℕ} {t : ℚ}

theorem amount_ge {gain : ℚ} {i : I} (h : Supplies (M i) N m t gain)
    (hn : Nat.card C.G ≤ N) (hm : Nat.card C.G ≤ m) :
    gain * H C M t m ≤ amount C M t m i :=
  h _ (φ C.f M i) (ε C.f M) (F (q C.f M)) (filtered _ (onto C.f M))
    (F_terminal _ C.isP hm) (F_terminal _ C.isP hn) (first C.f M) (ε_φ C.f M i)

omit [Algebra (ZMod 2) k] in
theorem amount_cyclic [CharP k 2] {i : I} [Finite (P i)] [IsCyclic (P i)]
    (hr : Nat.card (P i) = 2^r) (hlt : Nat.card C.G < 2^r)
    (he : M i = Model.full k (P i)) (ht : 0 < t) (ht' : t < 1) (m : ℕ) :
    t * H C M t m ≤ amount C M t m i := by
  rw [H,← Ranks.mass_eq _ ht]
  apply mass_mono ht ht' m
  intro n
  suffices ∀ L : Model k (P i), L = Model.full k (P i) →
      ∀ ψ : L.R →ₐ[k] B C.f M,
      (∀ p, ψ (group L.π p) = group (q C.f M) (C.f i p)) →
      finrank k (B C.f M ⧸ F (q C.f M) n) ≤
        finrank k (Fox.Der L.ε ψ (F (q C.f M)) n) from
    Nat.cast_le.mpr (this _ he (φ C.f M i) (φ_group C.f M i))
  rintro L rfl ψ hg
  exact auxiliary _ (onto C.f M) C.isP r hr hlt ψ (C.f i) hg n

variable [Fintype I] [∀ i, Fintype (P i)] [ContinuousMul Γ]

theorem grow {c : ℕ} (h : Loss c (resScalar k T.r T.continuous))
    (h₂ : ScalarH2 k Γ) (ht : 0 < t) (ht' : t < 1) (hm : Nat.card C.G ≤ m)
    (gain : I → ℚ) (hs : 1 + c*t ≤ ∑ i, gain i)
    (hi : ∀ i, gain i * H C M t m ≤ amount C M t m i) :
    ∃ D : Cover T 2, C.Larger D := by
  by_contra no
  have h₁ := budget C M h h₂ no ht ht' hm
  have hp : 0 ≤ H C M t m := Ranks.hilbert_nonneg _ ht ht' m
  have h₂ := mul_le_mul_of_nonneg_right hs hp
  rw [Finset.sum_mul] at h₂
  linarith only [h₁,h₂.trans (Finset.sum_le_sum (fun i _ => hi i))]

end Envelope
end
end UnitDistance.Ihara.Higher
