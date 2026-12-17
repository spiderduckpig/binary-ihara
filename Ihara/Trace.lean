module

public import Ihara.Vanishing
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Scalar lifting by finite trace sums

Let a group act on a discrete coefficient ring R containing k. Assume an
equivariant additive endomorphism D is onto and has kernel k. A scalar
two-cocycle factoring through a finite quotient can be integrated when
a trace-one element for that quotient is available in R.
-/

namespace Ihara

open Finset
noncomputable section
set_option autoImplicit false

variable {Γ R k G : Type} [Group Γ] [TopologicalSpace Γ] [CommRing R]
    [Field k] [Group G] [Fintype G]

structure Resolution (k Γ R : Type) [Field k] [Group Γ] [TopologicalSpace Γ] [CommRing R] where
  scalar : k →+* R
  faithful : Function.Injective scalar
  act : Γ → R →+* R
  identity : ∀ a, act 1 a = a
  mul : ∀ x y a, act (x*y) a = act x (act y a)
  fixed : ∀ x a, act x (scalar a) = scalar a
  smooth : ∀ a, IsLocallyConstant (fun x => act x a)
  D : R →+ R
  comm : ∀ x a, D (act x a) = act x (D a)
  onto : Function.Surjective D
  exactness : ∀ a, D a = 0 ↔ ∃ b, scalar b = a

namespace Resolution

variable (E : Resolution k Γ R) (π : Γ →* G) (w : G → R)

/-- For a trace-one element, w i is its conjugate by a lift of i. -/
def Weights : Prop :=
  (∑ i, w i) = 1 ∧ ∀ x i, E.act x (w i) = w (π x * i)

def primitive (f : G → G → k) (g : G) : R :=
  ∑ i, w (g*i) * E.scalar (f g i)

theorem sum_left (g : G) (f : G → R) : ∑ i, f (g*i) = ∑ i, f i :=
  Function.Bijective.sum_comp (Group.mulLeft_bijective g) f

theorem primitive_eq (hw : E.Weights π w) {f : G → G → k}
    (hf : ∀ x y z, f x y + f (x*y) z = f y z + f x (y*z))
    (x : Γ) (y : G) :
    E.primitive w f (π x) + E.act x (E.primitive w f y) =
      E.scalar (f (π x) y) + E.primitive w f (π x * y) := by
  have h₁ : E.primitive w f (π x) =
      ∑ i, w (π x * (y*i)) * E.scalar (f (π x) (y*i)) :=
    (sum_left y (fun j => w (π x*j) * E.scalar (f (π x) j))).symm
  have h₂ : E.scalar (f (π x) y) =
      ∑ i, w ((π x*y)*i) * E.scalar (f (π x) y) := by
    rw [← sum_mul,sum_left,hw.1,one_mul]
  rw [h₁,h₂]
  simp only [primitive,map_sum,map_mul,hw.2,E.fixed,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc (π x) y i,← mul_add,← mul_add,← map_add,← map_add,hf,add_comm]

theorem first_exact (hw : E.Weights π w) (v : G → R)
    (hv : ∀ x i, v (π x*i) = v (π x) + E.act x (v i)) :
    ∃ s, ∀ x, v (π x) = s - E.act x s := by
  let s := ∑ i, w i * v i
  refine ⟨s,fun x => ?_⟩
  have he : s = v (π x) + E.act x s := by
    calc
      s = ∑ i, w (π x*i) * v (π x*i) :=
        (sum_left (π x) (fun i => w i * v i)).symm
      _ = (∑ i, w (π x*i)) * v (π x) + ∑ i, w (π x*i) * E.act x (v i) := by
        simp only [hv,mul_add,sum_add_distrib,sum_mul]
      _ = v (π x) + E.act x s := by
        rw [sum_left,hw.1,one_mul]
        simp only [s,map_sum,map_mul,hw.2]
  exact eq_sub_iff_add_eq.mpr he.symm

theorem integrate (hp : IsLocallyConstant π) (hw : E.Weights π w)
    {f : G → G → k} (hf : ∀ x y z, f x y + f (x*y) z = f y z + f x (y*z)) :
    ∃ b : Γ → k, IsLocallyConstant b ∧ ∀ x y, f (π x) (π y) = b x + b y - b (x*y) := by
  let B := E.primitive w f
  have hD (x : Γ) (y : G) : E.D (B (π x*y)) = E.D (B (π x)) + E.act x (E.D (B y)) := by
    have he := congrArg E.D (E.primitive_eq π w hw hf x y)
    have hz : E.D (E.scalar (f (π x) y)) = 0 :=
      (E.exactness _).mpr ⟨f (π x) y,rfl⟩
    rw [map_add,map_add,E.comm,hz,zero_add] at he
    exact he.symm
  obtain ⟨s,hs⟩ := E.first_exact π w hw (fun i => E.D (B i)) hD
  obtain ⟨u,hu⟩ := E.onto s
  let C := fun x => B (π x) - (u - E.act x u)
  have hz (x : Γ) : E.D (C x) = 0 := by
    unfold C
    rw [map_sub,map_sub,E.comm,hu,hs,sub_self]
  choose b hb using fun x => (E.exactness _).mp (hz x)
  refine ⟨b,?_,?_⟩
  · have hC : IsLocallyConstant C :=
      (hp.comp B).comp₂ (E.smooth u) (fun a v => a - (u - v))
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    exact (hC.eventually_eq x).mono fun y hy =>
      E.faithful ((hb y).trans (hy.trans (hb x).symm))
  · intro x y
    apply E.faithful
    rw [map_sub,map_add,hb,hb,hb]
    have he : B (π x) + E.act x (B (π y)) = E.scalar (f (π x) (π y)) + B (π x * π y) :=
      E.primitive_eq π w hw hf x (π y)
    have hy : E.act x (C y) = C y := by rw [← hb y,E.fixed]
    rw [← hy]
    unfold C
    rw [map_mul,E.mul,map_sub,map_sub]
    rw [← sub_eq_of_eq_add he]
    abel

/-- A finite quotient with a trace-one element. -/
structure Stage where
  G : Type
  [group : Group G]
  [fintype : Fintype G]
  π : Γ →* G
  w : G → R
  onto : Function.Surjective π
  lc : IsLocallyConstant π
  weights : E.Weights π w

attribute [instance] Stage.group Stage.fintype

/-- Cofinal finite quotients carrying trace-one elements. -/
def FiniteTraces : Prop :=
  ∀ d : Γ × Γ → k, IsLocallyConstant d →
    ∃ (S : E.Stage) (f : S.G → S.G → k), ∀ x y, d (x,y) = f (S.π x) (S.π y)

theorem additive_primitive (ht : E.FiniteTraces) (b : chars k Γ) :
    ∃ z : R, ∀ x, E.act x z - z = E.scalar (b.val x) := by
  obtain ⟨S,f,hf⟩ := ht (fun p => b.val p.1) (b.property.1.comp_continuous continuous_fst)
  let v (g : S.G) := E.scalar (f g 1)
  have he (x : Γ) : v (S.π x) = E.scalar (b.val x) := by
    have h := hf x 1
    rw [map_one] at h
    exact congrArg E.scalar h.symm
  have hv (x : Γ) (i : S.G) : v (S.π x*i) = v (S.π x) + E.act x (v i) := by
    obtain ⟨y,rfl⟩ := S.onto i
    rw [← map_mul,he,he,he,E.fixed,b.property.2,map_add]
  obtain ⟨s,hs⟩ := E.first_exact S.π S.w S.weights v hv
  refine ⟨-s,fun x => ?_⟩
  rw [map_neg,← he,hs]
  abel

theorem scalarH2 (ht : E.FiniteTraces) : ScalarH2 k Γ := by
  intro d hd hc
  obtain ⟨S,f,hf⟩ := ht d hd
  have he (a b c : S.G) : f a b + f (a*b) c = f b c + f a (b*c) := by
    obtain ⟨x,rfl⟩ := S.onto a
    obtain ⟨y,rfl⟩ := S.onto b
    obtain ⟨z,rfl⟩ := S.onto c
    simpa only [hf,map_mul] using hc x y z
  obtain ⟨b,hb,hb'⟩ := E.integrate S.π S.w S.lc S.weights he
  exact ⟨b,hb,fun x y => (hf x y).trans (hb' x y)⟩

end Resolution
end
end Ihara
