module

public import Ihara.Cosets
public import Ihara.Equivariance
public import Ihara.AffineOrder
public import Ihara.TwoSheets

@[expose] public section

/-!
# Change of local tuples along a binary step

The tuple of embeddings of a global element is equivariant. On the
two cosets above a given coset, the values of the affine primitive
differ by one. The resulting linear equivalence on tuples commutes with
the one on the affine lattice.
-/

namespace Ihara.Cover
noncomputable section
set_option autoImplicit false
open asClosure Tuples

variable {O K Ω : Type} [CommRing O] [Field K] [Field Ω]
    [Algebra O K] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω]
    [IsSepClosed Ω] [IsGalois K Ω]
    {I : Type} {P : I → Type} [∀ i, Group (P i)]

section
variable {p : ℕ} [Fact p.Prime] [CharP Ω p]
    {D : ∀ i, PlaceData p K Ω (P i)} (C : Cover (PlaceData.places O D) p)
    (H : Subgroup C.G) (i : I)

def localMap : Gal((D i).Ψ/(D i).F) →* C.G := (C.f i).comp (D i).e

abbrev tuples := space (C.localMap i) (C.G ⧸ H)

def diagonal : subfield C H →+* C.tuples H i where
  toFun x := ⟨fun q => C.embedding H i q x,fun σ q => C.equivariant H i σ q x⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_add' x y := Subtype.ext (funext fun _ => map_add _ x y)
  map_mul' x y := Subtype.ext (funext fun _ => map_mul _ x y)

theorem diagonal_apply (x : subfield C H) (q : C.G ⧸ H) :
    (C.diagonal H i x).val q = C.embedding H i q x := rfl

theorem diagonal_mk (x : subfield C H) (g : C.G) :
    (C.diagonal H i x).val (QuotientGroup.mk g) = (D i).square.j (C.representative g x.val) :=
  C.embedding_mk H i g x

theorem diagonal_action (x : subfield C H) (s : Gal(Ω/K)) :
    (C.diagonal H i x).val (QuotientGroup.mk (C.actionMap s)) = (D i).square.j (s x.val) :=
  congrArg (D i).square.j (C.conjugate_actionMap H s x)

theorem diagonal_restrict {J : Subgroup C.G} (h : J ≤ H) {x : Ω}
    (hx : x ∈ subfield C H) (hx' : x ∈ subfield C J) (q : C.G ⧸ J) :
    (C.diagonal J i ⟨x,hx'⟩).val q =
      (C.diagonal H i ⟨x,hx⟩).val (Cosets.project h q) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  rw [Cosets.project_mk,C.diagonal_mk,C.diagonal_mk]

theorem tuple_fixed (u : C.tuples H i) (q : C.G ⧸ H) :
    u.val q ∈ IntermediateField.fixedField (D i).e.ker := by
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  intro σ hσ
  have he : C.localMap i σ = 1 := by
    change C.f i ((D i).e σ) = 1
    rw [MonoidHom.mem_ker.mp hσ,map_one]
  rw [u.property,he,one_smul]

end

namespace Primitive

variable [CharP Ω 2] {D : ∀ i, PlaceData 2 K Ω (P i)} {C : Cover (PlaceData.places O D) 2}
    {H : Subgroup C.G} {χ : H →* Multiplicative (ZMod 2)} {z : Ω}
    (hz : C.Primitive H χ z) (ho : Function.Surjective χ) (i : I)

def localValue (hz : C.Primitive H χ z) : C.tuples (nextSubgroup H χ) i :=
  C.diagonal _ i ⟨z,hz.mem⟩

theorem shifted (a : H) (ha : χ a = Multiplicative.ofAdd 1) (g : C.G) :
    (hz.localValue i).val (QuotientGroup.mk (g*a.val)) =
      (hz.localValue i).val (QuotientGroup.mk g) + 1 := by
  let s := C.representative a.val
  have hs : C.actionMap s = a.val := C.represents a.val
  have hm : C.actionMap s ∈ H := hs.symm ▸ a.property
  have he := hz.action s hm
  rw [show (⟨C.actionMap s,hm⟩ : H) = a from Subtype.ext hs,ha] at he
  have he' : s z = z+1 := by
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp (he.trans (map_one _))
  have hc := C.diagonal_action (nextSubgroup H χ) i ⟨z,hz.mem⟩ (C.representative g * s)
  rw [map_mul,C.represents,hs] at hc
  unfold localValue
  rw [hc,C.diagonal_mk]
  change (D i).square.j (C.representative g (s z)) = (D i).square.j (C.representative g z) + 1
  rw [he',map_add,map_one,map_add,map_one]

def double (hz : C.Primitive H χ z) (ho : Function.Surjective χ) :
    Double (C.localMap i) (C.G ⧸ H) (C.G ⧸ nextSubgroup H χ) where
  π := Cosets.project (next_le H χ)
  comm := Cosets.project_smul _
  z := hz.localValue i
  fibre := by
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨a,ha⟩ := ho (Multiplicative.ofAdd 1)
    exact ⟨QuotientGroup.mk g,QuotientGroup.mk (g*a.val),rfl,
      Cosets.project_right _ _ _,hz.shifted i a ha g,Cosets.two χ a ha g⟩

def tupleEquiv (hz : C.Primitive H χ z) (ho : Function.Surjective χ) :
    (C.tuples H i × C.tuples H i) ≃ₗ[(D i).F] C.tuples (nextSubgroup H χ) i :=
  (hz.double i ho).equiv

theorem tupleEquiv_apply (u v : C.tuples H i) (q : C.G ⧸ nextSubgroup H χ) :
    (hz.tupleEquiv i ho (u,v)).val q =
      u.val (Cosets.project (next_le H χ) q) +
      v.val (Cosets.project (next_le H χ) q) * (hz.localValue i).val q := rfl

theorem tupleEquiv_diagonal {a b : Ω} (ha : a ∈ subfield C H) (hb : b ∈ subfield C H)
    (hc : a + b*z ∈ subfield C (nextSubgroup H χ)) :
    hz.tupleEquiv i ho (C.diagonal H i ⟨a,ha⟩,C.diagonal H i ⟨b,hb⟩) =
      C.diagonal (nextSubgroup H χ) i ⟨a+b*z,hc⟩ := by
  let u := C.diagonal H i ⟨a,ha⟩
  let v := C.diagonal H i ⟨b,hb⟩
  let w := C.diagonal (nextSubgroup H χ) i ⟨a+b*z,hc⟩
  let J := nextSubgroup H χ
  have aux (q : C.G ⧸ J) :
      u.val (Cosets.project (next_le H χ) q) +
        v.val (Cosets.project (next_le H χ) q) * (hz.localValue i).val q = w.val q := by
    let j := C.embedding J i q
    let x : subfield C J := ⟨a,C.layer_le H χ ha⟩
    let y : subfield C J := ⟨b,C.layer_le H χ hb⟩
    let t : subfield C J := ⟨z,hz.mem⟩
    have h1 : u.val (Cosets.project (next_le H χ) q) = j x :=
      (C.diagonal_restrict H i (next_le H χ) ha x.property q).symm
    have h2 : v.val (Cosets.project (next_le H χ) q) = j y :=
      (C.diagonal_restrict H i (next_le H χ) hb y.property q).symm
    rw [h1,h2]
    exact (show j (x+y*t) = j x + j y * j t by rw [map_add,map_mul]).symm
  exact Subtype.ext (funext fun q => (hz.tupleEquiv_apply ho i u v q).trans (aux q))

variable [Module (ZMod 2) Ω]

theorem tupleEquiv_lattice (a b : C.lattice H) :
    hz.tupleEquiv i ho
        (C.diagonal H i ⟨a.val,((C.lattice_iff H _).mp a.property).1⟩,
         C.diagonal H i ⟨b.val,((C.lattice_iff H _).mp b.property).1⟩) =
      C.diagonal (nextSubgroup H χ) i ⟨(hz.affineEquiv ho (a,b)).val,
        ((C.lattice_iff _ _).mp (hz.affineEquiv ho (a,b)).property).1⟩ :=
  hz.tupleEquiv_diagonal ho i _ _ ((C.lattice_iff _ _).mp (hz.combine_mem a b)).1

end Primitive
end
end Ihara.Cover
