module

public import UnitDistance.Ihara.Higher.Powers
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.RingTheory.Congruence.Hom

@[expose] public section

/-!
# A quotient of the global group algebra with prescribed local actions

The kernels used in the ideal are kernels of linear maps on group algebras.
The corresponding group homomorphisms need not be injective. In particular
the quotient does not impose an independence condition on local generators.
-/
namespace UnitDistance.Ihara.Higher
open UnitDistance.GroupAugmentation Module
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

section
variable {k V W X : Type} [Field k] [AddCommGroup V] [AddCommGroup W] [AddCommGroup X]
    [Module k V] [Module k W] [Module k X]

theorem descend_linear (p : V →ₗ[k] W) (hp : Function.Surjective p)
    (u : V →ₗ[k] X) (hu : ∀ a, p a = 0 → u a = 0) :
    ∃ v : W →ₗ[k] X, ∀ a, v (p a) = u a := by
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  refine ⟨u.comp s,fun a => ?_⟩
  have h := hu (s (p a) - a) (by rw [map_sub]; exact sub_eq_zero.mpr (LinearMap.congr_fun hs (p a)))
  exact sub_eq_zero.mp ((map_sub u _ _).symm.trans h)

end

section
variable {k V W X : Type} [Field k] [Ring V] [Ring W] [Ring X]
    [Algebra k V] [Algebra k W] [Algebra k X]

theorem descend_alg (p : V →ₐ[k] W) (hp : Function.Surjective p)
    (u : V →ₐ[k] X) (hu : ∀ a, p a = 0 → u a = 0) :
    ∃ v : W →ₐ[k] X, ∀ a, v (p a) = u a := by
  obtain ⟨v,hv⟩ := descend_linear p.toLinearMap hp u.toLinearMap hu
  change ∀ a, v (p a) = u a at hv
  refine ⟨{ toFun := v
            map_zero' := map_zero v
            map_add' := map_add v
            map_one' := ?_
            map_mul' := ?_
            commutes' := ?_ },hv⟩
  · exact (congrArg v (map_one p).symm).trans ((hv 1).trans (map_one u))
  · intro a b
    obtain ⟨a,rfl⟩ := hp a
    obtain ⟨b,rfl⟩ := hp b
    rw [← map_mul,hv,hv,hv,map_mul]
  · intro c
    rw [← p.commutes c,hv,u.commutes]

end

/-- A spanning representation of a local group with an augmentation. -/
structure Model (k P : Type) [Field k] [Group P] where
  R : Type
  [ring : Ring R]
  [alg : Algebra k R]
  π : A k P →ₐ[k] R
  onto : Function.Surjective π
  ε : R →ₐ[k] k
  aug : ∀ a, ε (π a) = augmentation k P a

attribute [instance] Model.ring Model.alg

namespace Model
variable {k P : Type} [Field k] [Group P]

def ofMonoid {R : Type} [Ring R] [Algebra k R] (p : P →* R)
    (h : ∀ W : Submodule k R, (∀ g, p g ∈ W) → W = ⊤)
    (ε : R →ₐ[k] k) (he : ∀ g, ε (p g) = 1) : Model k P where
  R := R
  π := MonoidAlgebra.lift k R P p
  onto := by
    let φ := MonoidAlgebra.lift k R P p
    change Function.Surjective φ.toLinearMap
    apply LinearMap.range_eq_top.mp
    apply h
    intro g
    exact ⟨delta k g,by simp [φ,delta]⟩
  ε := ε
  aug := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp only [map_add,hx,hy]
    | single g c => simp [MonoidAlgebra.lift_single,he]

def full (k P : Type) [Field k] [Group P] : Model k P where
  R := A k P
  π := AlgHom.id k _
  onto := Function.surjective_id
  ε := augmentation k P
  aug _ := rfl

end Model

namespace Envelope
variable {k G I : Type} [Field k] [Group G] {P : I → Type} [∀ i, Group (P i)]
    (f : ∀ i, P i →* G) (M : ∀ i, Model k (P i))

def ideal : Submodule k (A k G) :=
  Submodule.span k {z | ∃ i, ∃ x : A k (P i), (M i).π x = 0 ∧
    ∃ a b : A k G, a * induced k (P i) (f i) x * b = z}

theorem left (a : A k G) {z : A k G} (hz : z ∈ ideal f M) : a*z ∈ ideal f M := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,x,hx,b,c,rfl⟩ := hz
    exact Submodule.subset_span ⟨i,x,hx,a*b,c,by simp only [mul_assoc]⟩
  | zero => simp
  | add _ _ _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem right (a : A k G) {z : A k G} (hz : z ∈ ideal f M) : z*a ∈ ideal f M := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,x,hx,b,c,rfl⟩ := hz
    exact Submodule.subset_span ⟨i,x,hx,b,c*a,by simp only [mul_assoc]⟩
  | zero => simp
  | add _ _ _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

def con : RingCon (A k G) :=
  (TwoSidedIdeal.mk' (ideal f M) (Submodule.zero_mem _) (Submodule.add_mem _)
    (Submodule.neg_mem _) (fun {_ _} => left f M _) (fun {_ _} => right f M _)).ringCon

abbrev B := (con f M).Quotient
def q : A k G →ₐ[k] B f M := (con f M).mkₐ k

theorem onto : Function.Surjective (q f M) := (con f M).mk'_surjective

instance finite [Finite G] : FiniteDimensional k (B f M) :=
  Module.Finite.of_surjective (q f M).toLinearMap (onto f M)

theorem kernel {a : A k G} : q f M a = 0 ↔ a ∈ ideal f M := by
  rw [← map_zero (q f M)]
  have he : q f M a = q f M 0 ↔ a-0 ∈ ideal f M := (con f M).eq
  rwa [sub_zero] at he

theorem kill (i : I) (x : A k (P i)) (hx : (M i).π x = 0) :
    q f M (induced k _ (f i) x) = 0 :=
  (kernel f M).mpr (Submodule.subset_span ⟨i,x,hx,1,1,by simp⟩)

theorem aug_kill (a : A k G) (ha : q f M a = 0) : augmentation k G a = 0 := by
  have hi : ideal f M ≤ LinearMap.ker (augmentation k G).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,x,hx,b,c,rfl⟩
    change augmentation k G (b * induced k (P i) (f i) x * c) = 0
    rw [map_mul,map_mul,augmentation_induced,← (M i).aug,hx,map_zero,mul_zero,zero_mul]
  exact hi ((kernel f M).mp ha)

def ε : B f M →ₐ[k] k :=
  (descend_alg (q f M) (onto f M) (augmentation k G) (aug_kill f M)).choose

@[simp] theorem ε_apply (a : A k G) : ε f M (q f M a) = augmentation k G a :=
  (descend_alg (q f M) (onto f M) (augmentation k G) (aug_kill f M)).choose_spec a

def φ (i : I) : (M i).R →ₐ[k] B f M :=
  (descend_alg (M i).π (M i).onto ((q f M).comp (induced k _ (f i))) (kill f M i)).choose

theorem φ_apply (i : I) (a : A k (P i)) :
    φ f M i ((M i).π a) = q f M (induced k _ (f i) a) :=
  (descend_alg (M i).π (M i).onto ((q f M).comp (induced k _ (f i)))
    (kill f M i)).choose_spec a

theorem φ_group (i : I) (g : P i) : φ f M i (group (M i).π g) = group (q f M) (f i g) := by
  rw [← basis_eq,φ_apply,induced_delta,basis_eq]

theorem ε_φ (i : I) (x : (M i).R) : ε f M (φ f M i x) = (M i).ε x := by
  obtain ⟨a,rfl⟩ := (M i).onto x
  rw [φ_apply,ε_apply,augmentation_induced,(M i).aug]

theorem first (b : B f M) : b ∈ F (q f M) 1 ↔ ε f M b = 0 := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    rw [power_one] at ha
    rw [AlgHom.toLinearMap_apply,ε_apply]
    exact ha
  · intro hb
    obtain ⟨a,rfl⟩ := onto f M b
    rw [ε_apply] at hb
    exact ⟨a,by rw [power_one]; exact hb,rfl⟩

end Envelope
end
end UnitDistance.Ihara.Higher
