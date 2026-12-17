module

public import UnitDistance.Ihara.Higher.Read
public import Ihara.Tower

@[expose] public section

/-!
# The old quotient contribution

The coefficient representation is allowed to be nonfaithful. Retaining
the original global group as the first coordinate of the graph still
makes separation of a fibre a strict increase.
-/
namespace UnitDistance.Ihara.Higher
open GroupAugmentation Module
open _root_.Ihara
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

section
variable {k G Γ B : Type} [Field k] [Group G] [Group Γ] [TopologicalSpace Γ]
    [Ring B] [Algebra k B]
    (q : A k G →ₐ[k] B) (hq : Function.Surjective q)
    (ρ : Γ →* G) (hρ : IsLocallyConstant ρ)

def inflateOld (n : ℕ) : old q n →ₗ[k] crossed ρ (U q n) where
  toFun a := ⟨fun x => a.val (ρ x),hρ.comp a.val,by
    intro x
    obtain ⟨v,hv,he⟩ := a.property
    rw [← he]
    exact diff_mem q hq hv (ρ x),by
    intro x y
    obtain ⟨v,hv,he⟩ := a.property
    rw [← he]
    funext g
    simp only [map_mul,coboundary_formula,Pi.add_apply,shift_apply,mul_assoc]
    abel⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem potential {n : ℕ} (h : Function.Surjective ρ)
    (a : crossed ρ (U q n)) (ha : ∀ x y, ρ x = ρ y → a.val x = a.val y) :
    ∃ v : G → k, ∀ x g, v (g * ρ x) - v g = a.val x g := by
  obtain ⟨s,hs⟩ := h.hasRightInverse
  refine ⟨fun g => a.val (s g) 1,?_⟩
  intro x g
  have h₁ : a.val (s (g * ρ x)) = a.val (s g * x) := ha _ _ (by rw [hs,map_mul,hs])
  dsimp only
  rw [h₁,a.property.2.2,Pi.add_apply,shift_apply,hs,one_mul,add_sub_cancel_left]

theorem shrink {n : ℕ} (a : crossed ρ (U q n)) (h : Function.Surjective q) :
    a.val ∈ crossed ρ (low k G n) :=
  ⟨a.property.1,fun x => sub_low q h n (a.property.2.1 x),a.property.2.2⟩

end

namespace Envelope
variable {k G Γ : Type} [Field k] [Group G] [Group Γ] [TopologicalSpace Γ]
    (ρ : Γ →* G) (hρ : IsLocallyConstant ρ)
    {I : Type} {P : I → Type} [∀ i, Group (P i)]
    (f : ∀ i, P i →* G) (M : ∀ i, Model k (P i))

theorem old_dim [Finite G] (n : ℕ) :
    finrank k (old (q f M) n) + 1 = finrank k (B f M ⧸ F (q f M) (n+1)) := by
  refine old_rank (q f M) (onto f M) (ε f M) (fun g => ?_) (fun b => (first f M b).mp) n
  rw [← basis_eq,ε_apply,augmentation_delta]

theorem in_old (hs : Function.Surjective ρ) {n : ℕ}
    (a : crossed ρ (U (q f M) n))
    (v : G → k) (hv : ∀ x g, v (g * ρ x) - v g = a.val x g)
    (hr : Reads f M v) :
    a ∈ (inflateOld (q f M) (onto f M) ρ hρ n).range := by
  have hd : ∀ g, diff (shift k G) g v ∈ U (q f M) n := by
    intro g
    obtain ⟨x,rfl⟩ := hs g
    rw [show diff (shift k G) (ρ x) v = a.val x from funext (hv x)]
    exact a.property.2.1 x
  exact ⟨⟨_,diff_old f M v hr hd⟩, Subtype.ext (funext fun x => funext (hv x))⟩

end Envelope
end
end UnitDistance.Ihara.Higher
