module

public import Ihara.Lift
public import Ihara.Vanishing

@[expose] public section

/-!
# Propagation of the scalar index bound

The target is a product indexed by the local places. The coefficient
module lies in a finite difference level of the regular representation.
No lifting hypothesis on the local groups is required.
-/

namespace Ihara

open Module
noncomputable section
set_option autoImplicit false

variable {Γ I G k : Type} [Group Γ] [TopologicalSpace Γ] [Group G] [Field k]
    {H : I → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    (r : ∀ i, H i →* Γ) (hr : ∀ i, Continuous (r i))

def resScalar (k : Type) [Field k] (r : ∀ i, H i →* Γ) (hr : ∀ i, Continuous (r i)) :
    chars k Γ →ₗ[k] (∀ i, chars k (H i)) where
  toFun a i := ⟨fun x => a.val (r i x),a.property.1.comp_continuous (hr i),by
    intro x y
    simp only [map_mul,a.property.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def res (r : ∀ i, H i →* Γ) (hr : ∀ i, Continuous (r i))
    (ρ : Γ →* G) (U : Submodule k (G → k)) :
    crossed ρ U →ₗ[k] (∀ i, crossed (ρ.comp (r i)) U) where
  toFun a i := ⟨fun x => a.val (r i x),a.property.1.comp_continuous (hr i),
    fun x => a.property.2.1 (r i x),by
      intro x y
      simp only [map_mul,a.property.2.2,MonoidHom.comp_apply]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (ρ : Γ →* G)

theorem local_exact {U : Submodule k (G → k)} (Q : TrivialQuotient U) :
    (LinearMap.piMap (fun i => Q.onCrossed (ρ.comp (r i)))).ker ≤
      (LinearMap.piMap (fun i => Q.incl (ρ.comp (r i)))).range := by
  intro a ha
  have h (i : I) : a i ∈ (Q.incl (ρ.comp (r i))).range :=
    Q.exact_middle _ (congrFun (LinearMap.mem_ker.mp ha) i)
  change ∀ i, ∃ b, Q.incl (ρ.comp (r i)) b = a i at h
  choose b hb using h
  exact ⟨b,funext hb⟩

theorem res_step {U : Submodule k (G → k)} (Q : TrivialQuotient U)
    {d c : ℕ} (h : Loss c (resScalar k r hr))
    (hs : Function.Surjective (Q.onCrossed ρ))
    (hd : Loss d (res r hr ρ Q.lower)) : Loss (d+c) (res r hr ρ U) := by
  refine Loss.extension _ hd h (Q.incl ρ) (Q.onCrossed ρ)
    (LinearMap.piMap (fun i => Q.incl (ρ.comp (r i))))
    (LinearMap.piMap (fun i => Q.onCrossed (ρ.comp (r i))))
    (Q.incl_injective ρ) hs ?_ (Q.on_incl ρ) (local_exact r ρ Q)
    (fun _ => rfl) (fun _ => funext fun _ => Subtype.ext rfl)
  intro a b he
  exact funext fun i => Q.incl_injective _ (congrFun he i)

variable [Fintype G] [ContinuousMul Γ]

theorem res_loss (hρ : IsLocallyConstant ρ) {c : ℕ} (h : Loss c (resScalar k r hr))
    (h₂ : ScalarH2 k Γ)
    {U : Submodule k (G → k)} (hU : Invariant U) {n : ℕ} (hn : U ≤ low k G n) :
    Loss (c * finrank k U) (res r hr ρ U) := by
  refine induction_low (fun V => V ≤ low k G n →
    Loss (c * finrank k V) (res r hr ρ V)) ?_ ?_ hU hn hn
  · intro _
    rw [finrank_bot,mul_zero]
    apply Loss.surj
    intro a
    refine ⟨0,?_⟩
    rw [map_zero]
    funext i
    apply Subtype.ext
    funext x
    exact ((Submodule.mem_bot k).mp ((a i).property.2.1 x)).symm
  · intro V hi Q ih hv
    rw [Q.dimension,Nat.mul_add,Nat.mul_one]
    have hl := Q.lower_le.trans hv
    exact res_step r hr ρ Q h
      (Q.lift_char ρ hρ hi (vanish_low ρ hρ h₂ (Q.lower_invariant hi) hl)) (ih hl)

theorem res_low (hρ : IsLocallyConstant ρ) {c : ℕ} (h : Loss c (resScalar k r hr))
    (h₂ : ScalarH2 k Γ) (n : ℕ) :
    Loss (c * dim k G n) (res r hr ρ (low k G n)) :=
  res_loss r hr ρ hρ h h₂ (low_invariant n) le_rfl

end
end Ihara
