module

public import Ihara.LocalConditions
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Enlarging the finite quotient

The image of the graph of a continuous cocycle sits inside a regular
wreath product. It maps onto the original group, and the map fails to be
injective when the cocycle separates a fibre of the original quotient.
-/

namespace Ihara

noncomputable section
set_option autoImplicit false

@[ext] structure Wreath (k G : Type) where
  g : G
  v : G → k

namespace Wreath

variable {k G H : Type} [Field k] [Group G] [Group H]

theorem shift_one (v : G → k) : shift k G 1 v = v := by
  funext x
  simp

instance : Group (Wreath k G) where
  one := ⟨1,0⟩
  mul u v := ⟨u.g*v.g,u.v + shift k G u.g v.v⟩
  inv u := ⟨u.g⁻¹,-shift k G u.g⁻¹ u.v⟩
  one_mul u := by
    apply Wreath.ext
    · exact one_mul _
    · change 0 + shift k G 1 u.v = u.v
      rw [shift_one,zero_add]
  mul_one u := by
    apply Wreath.ext
    · exact mul_one _
    · change u.v + shift k G u.g 0 = u.v
      rw [map_zero,add_zero]
  mul_assoc u v w := by
    apply Wreath.ext
    · exact mul_assoc _ _ _
    · change u.v + shift k G u.g v.v + shift k G (u.g*v.g) w.v =
        u.v + shift k G u.g (v.v + shift k G v.g w.v)
      rw [map_add,shift_mul,add_assoc]
  inv_mul_cancel u := by
    apply Wreath.ext
    · exact inv_mul_cancel _
    · exact neg_add_cancel _

def forget : Wreath k G →* G where
  toFun u := u.g
  map_one' := rfl
  map_mul' _ _ := rfl

def equiv (k G : Type) : Wreath k G ≃ G × (G → k) where
  toFun u := (u.g,u.v)
  invFun u := ⟨u.1,u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype k] [Fintype G] : Fintype (Wreath k G) := by
  classical
  exact Fintype.ofEquiv _ (equiv k G).symm

theorem isP {p : ℕ} [Fact p.Prime] [Fintype G] (h : IsPGroup p G) :
    IsPGroup p (Wreath (ZMod p) G) := by
  classical
  obtain ⟨m,hm⟩ := h.exists_card_eq
  apply IsPGroup.of_card (n := m + Fintype.card G)
  rw [Nat.card_congr (equiv (ZMod p) G), Nat.card_prod, hm,
    Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, pow_add]

def graph (ρ : H →* G) (v : H → G → k)
    (h : ∀ x y, v (x*y) = v x + shift k G (ρ x) (v y)) : H →* Wreath k G where
  toFun x := ⟨ρ x,v x⟩
  map_one' := by
    refine Wreath.ext (map_one ρ) ?_
    have hz := h 1 1
    rw [one_mul,map_one,shift_one] at hz
    exact (add_left_cancel (show v 1 + v 1 = v 1 + 0 by rw [add_zero]; exact hz.symm))
  map_mul' x y := Wreath.ext (map_mul ρ x y) (h x y)

end Wreath

variable {Γ I : Type} [Group Γ] [TopologicalSpace Γ]
    {P : I → Type} [∀ i, Group (P i)] {A : Places Γ P} {p : ℕ} [Fact p.Prime]

namespace Cover

variable (C : Cover A p)

/-- Strict domination records the transition homomorphism as well as the order. -/
def Larger (D : Cover A p) : Prop :=
  Fintype.card C.G < Fintype.card D.G ∧
  ∃ q : D.G →* C.G, Function.Surjective q ∧ ∀ x, q (D.ρ x) = C.ρ x

theorem enlarge {n : ℕ} (a : crossed C.ρ (low (ZMod p) C.G n))
    (d : ∀ i, cocycles (ZMod p) (C.f i) n)
    (hd : ∀ i x, (d i).val (A.e i x) = a.val (A.r i x))
    (hxy : ∃ x y, C.ρ x = C.ρ y ∧ a.val x ≠ a.val y) :
    ∃ D : Cover A p, C.Larger D := by
  classical
  let φ := Wreath.graph C.ρ a.val a.property.2.2
  let ψ (i : I) := Wreath.graph (C.f i) (d i).val
    (fun x y => funext ((d i).property.2 x y))
  have he (i : I) (x : A.H i) : ψ i (A.e i x) = φ (A.r i x) :=
    Wreath.ext (C.agrees i x) (hd i x)
  have im (i : I) (g : P i) : ψ i g ∈ φ.range := by
    obtain ⟨x,rfl⟩ := A.onto i g
    exact ⟨A.r i x,(he i x).symm⟩
  have hl : IsLocallyConstant φ := C.lc.comp₂ a.property.1 Wreath.mk
  have hl' : IsLocallyConstant φ.rangeRestrict := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    exact (hl.eventually_eq x).mono (fun _ h => Subtype.ext h)
  letI : Fintype φ.range := Fintype.ofFinite _
  let D : Cover A p :=
    { G := φ.range
      isP := (Wreath.isP C.isP).to_subgroup _
      ρ := φ.rangeRestrict
      onto := φ.rangeRestrict_surjective
      lc := hl'
      f := fun i => (ψ i).codRestrict φ.range (im i)
      agrees := fun i x => Subtype.ext (he i x) }
  let q : φ.range →* C.G := Wreath.forget.comp φ.range.subtype
  have hs : Function.Surjective q := by
    intro g
    obtain ⟨x,rfl⟩ := C.onto g
    exact ⟨φ.rangeRestrict x,rfl⟩
  refine ⟨D,Fintype.card_lt_of_surjective_not_injective q hs ?_,q,hs,fun _ => rfl⟩
  intro hinj
  obtain ⟨x,y,hxy,hne⟩ := hxy
  have he' : φ.rangeRestrict x = φ.rangeRestrict y := hinj hxy
  exact hne (congrArg (fun z : φ.range => z.val.v) he')

end Cover
end
end Ihara
