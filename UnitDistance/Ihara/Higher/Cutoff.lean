module

public import UnitDistance.Ihara.Higher.Envelope
public import Ihara.Cocycle

@[expose] public section

/-!
# Dual coefficient modules as finite difference levels

Evaluation on the group embeds the annihilator of the nth augmentation
power. Its first differences lie in the preceding module. These facts
allow the scalar restriction calculation to be used without a change of
the ambient group, even when the algebra quotient loses directions.
-/
namespace UnitDistance.Ihara.Higher
open GroupAugmentation Module
open _root_.Ihara
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {k G B : Type} [Field k] [Group G] [Ring B] [Algebra k B]
  (q : A k G →ₐ[k] B)

def eval : (B →ₗ[k] k) →ₗ[k] (G → k) where
  toFun ℓ g := ℓ (group q g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_inj (hq : Function.Surjective q) : Function.Injective (eval q) := by
  intro u v he
  have h : (u - v).ker = ⊤ := generated q hq _ (by
    intro g
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (congrFun he g)))
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp h)

def U (n : ℕ) : Submodule k (G → k) := (F q n).dualAnnihilator.map (eval q)

theorem mem_U {n : ℕ} {a : G → k} : a ∈ U q n ↔
    ∃ ℓ : B →ₗ[k] k, (∀ y ∈ F q n, ℓ y = 0) ∧ ∀ g, ℓ (group q g) = a g := by
  constructor
  · rintro ⟨ℓ,hℓ,rfl⟩
    exact ⟨ℓ,((F q n).mem_dualAnnihilator ℓ).mp hℓ,fun _ => rfl⟩
  · rintro ⟨ℓ,hℓ,he⟩
    exact ⟨ℓ,((F q n).mem_dualAnnihilator ℓ).mpr hℓ,funext he⟩

theorem rank_U [FiniteDimensional k B] (hq : Function.Surjective q) (n : ℕ) :
    finrank k (U q n) = finrank k (B ⧸ F q n) :=
  ((F q n).dualAnnihilator.equivMapOfInjective (eval q) (eval_inj q hq)).finrank_eq.symm.trans
    (Subspace.quotEquivAnnihilator (F q n)).finrank_eq.symm

def times (x : B) : B →ₗ[k] B where
  toFun b := b*x
  map_add' _ _ := add_mul ..
  map_smul' _ _ := smul_mul_assoc ..

theorem diff_mem (hq : Function.Surjective q) {n : ℕ} {a : G → k} (ha : a ∈ U q (n+1))
    (g : G) : diff (shift k G) g a ∈ U q n := by
  obtain ⟨ℓ,hℓ,he⟩ := (mem_U q).mp ha
  refine (mem_U q).mpr ⟨ℓ.comp (times (group q g - 1)),fun y hy =>
    hℓ _ ((filtered q hq).mul hy (F_diff q g)),?_⟩
  intro x
  change ℓ (group q x * (group q g - 1)) = a (x*g) - a x
  rw [mul_sub,mul_one,← map_mul,map_sub,he,he]

theorem invariant (hq : Function.Surjective q) (n : ℕ) : Invariant (U q n) := by
  intro g v hv
  obtain ⟨ℓ,hℓ,he⟩ := (mem_U q).mp hv
  refine (mem_U q).mpr ⟨ℓ.comp (times (group q g)),?_,?_⟩
  · intro b hb
    apply hℓ
    have h0 : group q g ∈ F q 0 := by rw [(filtered q hq).whole]; trivial
    exact (filtered q hq).mul hb h0
  · intro x
    change ℓ (group q x * group q g) = v (x*g)
    rw [← map_mul,he]

theorem sub_low (hq : Function.Surjective q) (n : ℕ) : U q n ≤ low k G n := by
  induction n with
  | zero =>
    intro a ha
    obtain ⟨ℓ,hℓ,he⟩ := (mem_U q).mp ha
    rw [low,level_zero,Submodule.mem_bot]
    exact funext fun g => (he g).symm.trans (hℓ _ (by rw [(filtered q hq).whole]; trivial))
  | succ n ih =>
    intro a ha
    exact (mem_step _ _ a).mpr fun g => ih (diff_mem q hq ha g)

theorem diff_vanish (hq : Function.Surjective q) {n : ℕ} {ℓ : B →ₗ[k] k}
    (hh : ∀ g, diff (shift k G) g (eval q ℓ) ∈ U q n) :
    ∀ a ∈ F q (n+1), ℓ a = 0 := by
  suffices h : F q (n+1) ≤ ℓ.ker from fun a ha => h ha
  apply F_step
  intro b hb g
  obtain ⟨ℓ',hℓ',he⟩ := (mem_U q).mp (hh g)
  have eq : ℓ.comp (times (group q g - 1)) = ℓ' := by
    apply eval_inj q hq
    funext x
    change ℓ (group q x * (group q g - 1)) = ℓ' (group q x)
    rw [he x]
    change ℓ (group q x * (group q g - 1)) = ℓ (group q (x*g)) - ℓ (group q x)
    rw [mul_sub,mul_one,map_sub,map_mul (group q)]
  exact (LinearMap.congr_fun eq b).trans (hℓ' b hb)

def old (n : ℕ) := (U q (n+1)).map (coboundary k G)

theorem old_rank [Finite G] [FiniteDimensional k B] (hq : Function.Surjective q)
    (ε : B →ₐ[k] k) (hε : ∀ g, ε (group q g) = 1)
    (he : ∀ b ∈ F q 1, ε b = 0) (n : ℕ) :
    finrank k (old q n) + 1 = finrank k (B ⧸ F q (n+1)) := by
  have hk : (coboundary k G).ker = low k G 1 := by
    ext v
    rw [LinearMap.mem_ker, low, mem_step _ 0]
    simp only [level_zero, Submodule.mem_bot]
    exact funext_iff
  have hl : low k G 1 ≤ U q (n+1) := by
    intro v hv
    refine (mem_U q).mpr ⟨v 1 • ε.toLinearMap,?_,?_⟩
    · intro b hb
      simp [he b ((filtered q hq).anti (show 1 ≤ n+1 by omega) hb)]
    · intro g
      simp [hε, ((mem_low_one k G v).mp hv g).symm]
  have hr := rank_restrict (U q (n+1)) (coboundary k G)
  rw [hk,inf_eq_right.mpr hl,rank_U q hq,show finrank k (low k G 1) = 1 from dim_one k G] at hr
  exact hr

end
end UnitDistance.Ihara.Higher
