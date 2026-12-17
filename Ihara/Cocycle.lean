module

public import Ihara.Slices

@[expose] public section

/-!
# Crossed homomorphisms in the regular function representation

The equations defining the subspace use the action by right translation.
For the identity homomorphism evaluation at the group identity integrates a
cocycle to a scalar potential, unique up to a constant.
-/

namespace Ihara

open Module Finset
noncomputable section
set_option autoImplicit false

variable (k : Type*) [Field k] {P G : Type*} [Group P] [Group G]

def cocycles (f : P →* G) (n : ℕ) : Submodule k (P → G → k) where
  carrier := {v | (∀ a, v a ∈ low k G n) ∧
    ∀ a b x, v (a*b) x = v a x + v b (x * f a)}
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, by simp⟩
  add_mem' := by
    intro v w hv hw
    refine ⟨fun a => Submodule.add_mem _ (hv.1 a) (hw.1 a), ?_⟩
    intro a b x
    simp only [Pi.add_apply, hv.2, hw.2, add_add_add_comm]
  smul_mem' := by
    intro c v hv
    refine ⟨fun a => Submodule.smul_mem _ c (hv.1 a), ?_⟩
    intro a b x
    simp only [Pi.smul_apply, hv.2, smul_add]

def reverseRows (P G : Type*) [Group P] : (P → G → k) →ₗ[k] (P → G → k) where
  toFun v x := v x⁻¹
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reverseRows_injective : Function.Injective (reverseRows k P G) := by
  intro a b h
  funext x
  have he : a (x⁻¹)⁻¹ = b (x⁻¹)⁻¹ := congrFun h x⁻¹
  simpa only [inv_inv] using he

theorem fixed_is_cocycle (f : P →* G) (n : ℕ) :
    (mixed k P G n ⊓ level (twist k f) 1).map (reverseRows k P G) ≤ cocycles k f n := by
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨fun a => mixed_rows hv.1 a⁻¹, ?_⟩
  intro a b x
  change v (a*b)⁻¹ x = v a⁻¹ x + v b⁻¹ (x*f a)
  have h (p : P) := congrFun (congrFun ((mem_one _ v).mp hv.2 a) p) x
  have h₁ := h a⁻¹
  have h₂ := h (a*b)⁻¹
  simp only [twist_apply, mixed_normalized hv.1, Pi.zero_apply, inv_mul_cancel, mul_inv_rev,
    mul_assoc, mul_one, add_zero] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]
  ring

variable [Fintype P] [Fintype G]

def z (f : P →* G) (n : ℕ) : ℕ := finrank k (cocycles k f n)

theorem fixed_bound (f : P →* G) (n : ℕ) :
    finrank k ↥(mixed k P G n ⊓ level (twist k f) 1) ≤ z k f n := by
  have h := Submodule.finrank_mono (fixed_is_cocycle k f n)
  have e := rank_restrict (mixed k P G n ⊓ level (twist k f) 1) (reverseRows k P G)
  rw [LinearMap.ker_eq_bot.mpr (reverseRows_injective k), inf_bot_eq, finrank_bot,
    Nat.add_zero] at e
  rwa [e] at h

/-- Coefficientwise cumulative inequality, before specializing the Hilbert variable. -/
theorem local_bound (f : P →* G) (n : ℕ) :
    ∑ i ∈ range n, jump k P (i+1) * dim k G (n-i) ≤
      ∑ i ∈ range n, jump k P i * z k f (n-i) := by
  have h := orbit_bound (twist k f) (mixed k P G) mixed_zero (twist_drop f)
    (twist_identity f) (twist_mul f) n n le_rfl
  exact (mixed_lower k P G n).trans (h.trans (sum_le_sum fun i _ =>
    Nat.mul_le_mul_left _ (fixed_bound k f (n-i))))

def coboundary (G : Type*) [Group G] : (G → k) →ₗ[k] (G → G → k) :=
  LinearMap.pi (diff (shift k G))

theorem coboundary_formula (v : G → k) (a x : G) :
    coboundary k G v a x = v (x*a) - v x := rfl

theorem identity_image (n : ℕ) :
    (low k G (n+1)).map (coboundary k G) = cocycles k (MonoidHom.id G) n := by
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨(mem_step _ _ v).mp hv, ?_⟩
    intro a b x
    simp only [coboundary_formula, MonoidHom.id_apply, mul_assoc]
    ring
  · intro v hv
    let g : G → k := fun x => v x 1
    have he : coboundary k G g = v := by
      funext a x
      have h := hv.2 x a 1
      simp only [one_mul, MonoidHom.id_apply] at h
      rw [coboundary_formula]
      change v (x*a) 1 - v x 1 = v a x
      rw [h,add_sub_cancel_left]
    refine ⟨g, (mem_step _ _ g).mpr ?_, he⟩
    intro a
    rw [show diff (shift k G) a g = v a from congrFun he a]
    exact hv.1 a

theorem identity_count (n : ℕ) :
    z k (MonoidHom.id G) n + 1 = dim k G (n+1) := by
  have hk : (coboundary k G).ker = low k G 1 := by
    ext v
    rw [LinearMap.mem_ker, low, mem_step _ 0]
    simp only [level_zero, Submodule.mem_bot]
    exact funext_iff
  have hr := rank_restrict (low k G (n+1)) (coboundary k G)
  rw [identity_image k, hk,
    inf_eq_right.mpr (level_mono (shift k G) (show 1 ≤ n+1 by omega))] at hr
  exact (congrArg (z k (MonoidHom.id G) n + ·) (dim_one k G).symm).trans hr

theorem z_zero (f : P →* G) : z k f 0 = 0 := by
  have h : cocycles k f 0 = ⊥ := by
    apply bot_unique
    intro v hv
    apply (Submodule.mem_bot k).mpr
    funext a
    simpa only [low, level_zero, Submodule.mem_bot, Pi.zero_apply] using hv.1 a
  simp [z,h]

end
end Ihara
