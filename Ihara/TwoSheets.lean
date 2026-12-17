module

public import Ihara.Tuples
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Linear coordinates on a double cover of Galois sets

Over each fibre the primitive takes two values differing by one.
Pointwise interpolation is equivariant because its coefficients are
uniquely determined. The construction includes the split case.
-/

namespace Ihara.Tuples
noncomputable section
set_option autoImplicit false

variable {F Ψ G : Type} [Field F] [Field Ψ] [Algebra F Ψ] [Group G]
    {r : Gal(Ψ/F) →* G} {X Y : Type} [MulAction G X] [MulAction G Y]

structure Double (r : Gal(Ψ/F) →* G) (X Y : Type) [MulAction G X] [MulAction G Y] where
  π : Y → X
  comm : ∀ g : G, ∀ y, π (g • y) = g • π y
  z : space r Y
  fibre : ∀ x, ∃ u v, π u = x ∧ π v = x ∧ z.val v = z.val u + 1 ∧
    ∀ w, π w = x → w = u ∨ w = v

namespace Double

variable (D : Double r X Y)

def combine : (space r X × space r X) →ₗ[F] space r Y where
  toFun a := ⟨fun y => a.1.val (D.π y) + a.2.val (D.π y)*D.z.val y,by
    intro σ y
    simp only [map_add,map_mul,action,D.comm]⟩
  map_add' a b := by
    apply Subtype.ext
    funext y
    change (a.1.val (D.π y) + b.1.val (D.π y)) + (a.2.val (D.π y) + b.2.val (D.π y)) * D.z.val y =
      (a.1.val (D.π y) + a.2.val (D.π y) * D.z.val y) + (b.1.val (D.π y) + b.2.val (D.π y) * D.z.val y)
    ring
  map_smul' c a := by
    apply Subtype.ext
    funext y
    change c • a.1.val (D.π y) + (c • a.2.val (D.π y)) * D.z.val y =
      c • (a.1.val (D.π y) + a.2.val (D.π y) * D.z.val y)
    rw [smul_add,smul_mul_assoc]

theorem combine_apply (a b : space r X) (y : Y) :
    (D.combine (a,b)).val y = a.val (D.π y) + b.val (D.π y) * D.z.val y := rfl

theorem unique (x : X) (a b c d : Ψ)
    (h : ∀ y, D.π y = x → a + b*D.z.val y = c + d*D.z.val y) : a = c ∧ b = d := by
  obtain ⟨u,v,hu,hv,he,_⟩ := D.fibre x
  have h1 := h u hu
  have h2 := h v hv
  rw [he,mul_add,mul_one,mul_add,mul_one,← add_assoc,← add_assoc,h1] at h2
  have h3 := add_left_cancel h2
  rw [h3] at h1
  exact ⟨add_right_cancel h1,h3⟩

theorem injective : Function.Injective D.combine := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have h (x : X) : a.val x = c.val x ∧ b.val x = d.val x := by
    apply D.unique x
    intro y hy
    have hh := congrFun (congrArg Subtype.val he) y
    rw [D.combine_apply,D.combine_apply,hy] at hh
    exact hh
  exact Prod.ext (Subtype.ext (funext fun x => (h x).1)) (Subtype.ext (funext fun x => (h x).2))

theorem solve (f : Y → Ψ) (x : X) :
    ∃ a b : Ψ, ∀ y, D.π y = x → a + b*D.z.val y = f y := by
  obtain ⟨u,v,hu,hv,he,h⟩ := D.fibre x
  let b := f v - f u
  refine ⟨f u - b*D.z.val u,b,fun y hy => ?_⟩
  rcases h y hy with rfl | rfl
  · rw [sub_add_cancel]
  · rw [he]
    unfold b
    ring

theorem surjective : Function.Surjective D.combine := by
  intro f
  choose a b hab using D.solve f.val
  have h (σ : Gal(Ψ/F)) (x : X) : σ (a x) = a (r σ • x) ∧ σ (b x) = b (r σ • x) := by
    apply D.unique (r σ • x)
    intro y hy
    rw [hab _ _ hy]
    let w := (r σ)⁻¹ • y
    have hw : D.π w = x := by rw [show w = (r σ)⁻¹ • y from rfl,D.comm,hy,inv_smul_smul]
    have he := congrArg σ (hab x w hw)
    rw [map_add,map_mul,action,action,show r σ • w = y from smul_inv_smul _ _] at he
    exact he
  let A : space r X := ⟨a,fun σ x => (h σ x).1⟩
  let B : space r X := ⟨b,fun σ x => (h σ x).2⟩
  exact ⟨(A,B),Subtype.ext (funext fun y => hab _ y rfl)⟩

def equiv : (space r X × space r X) ≃ₗ[F] space r Y :=
  LinearEquiv.ofBijective D.combine ⟨D.injective,D.surjective⟩

theorem equiv_apply (a b : space r X) (y : Y) :
    (D.equiv (a,b)).val y = a.val (D.π y) + b.val (D.π y) * D.z.val y := rfl

end Double
end
end Ihara.Tuples
