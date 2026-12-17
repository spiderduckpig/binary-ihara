module

public import UnitDistance.Ihara.NormalizationMap
public import UnitDistance.Ihara.BinaryCode
public import Ihara.BranchEmbedding

@[expose] public section

/-!
# Descent of reciprocal-chart integrality along a binary cover

An invariant test closed under sums and products can be descended by
the quadratic trace and norm. The test we will use asks that all local
conjugates be integral and that the element lie on the overlap.
-/
namespace UnitDistance.Ihara.Genus
open _root_.Ihara _root_.Ihara.asClosure Curve
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 3000

variable {O K Ω : Type} [CommRing O] [Field K] [Field Ω]
    [Algebra O K] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω]
    [IsSepClosed Ω] [IsGalois K Ω] [CharP Ω 2]
    {I : Type} {P : I → Type} [∀ i, Group (P i)]
    {D : ∀ i, PlaceData 2 K Ω (P i)} (C : Cover (PlaceData.places O D) 2)

theorem conjugate_pair {H : Subgroup C.G} {χ : H →* Multiplicative (ZMod 2)}
    {z : Ω} (hz : C.Primitive H χ z) (ho : Function.Surjective χ)
    {x : Ω} (hx : x ∈ subfield C (nextSubgroup H χ)) :
    ∃ σ : Gal(Ω/K), x + σ x ∈ subfield C H ∧ x * σ x ∈ subfield C H := by
  obtain ⟨σ,hm,he⟩ := hz.translate ho
  obtain ⟨a,b,ha,hb,rfl,_⟩ := hz.binary_span ho hx
  have hσ : σ (a+b*z) = a+b*z+b := by
    rw [map_add,map_mul,(C.fixed_iff _ _).mp ha σ hm,(C.fixed_iff _ _).mp hb σ hm,
      sub_eq_iff_eq_add.mp he]
    ring
  refine ⟨σ,?_⟩
  rw [hσ,← add_assoc,Code.twice,zero_add]
  refine ⟨hb,?_⟩
  have hnorm : (a+b*z)*(a+b*z+b) = a^2+a*b+b^2*(z^2-z) := by
    linear_combination (a*b+b^2) * Code.twice z
  rw [hnorm]
  exact add_mem (add_mem (pow_mem ha _) (mul_mem ha hb))
    (mul_mem (pow_mem hb _) hz.difference)

theorem descend {A : Type} [CommRing A] [Algebra A Ω]
    (Good : Ω → Prop)
    (hadd : ∀ {x y}, Good x → Good y → Good (x+y))
    (hmul : ∀ {x y}, Good x → Good y → Good (x*y))
    (haut : ∀ {x}, Good x → ∀ σ : Gal(Ω/K), Good (σ x))
    (hbase : ∀ x : K, Good (algebraMap K Ω x) → IsIntegral A (algebraMap K Ω x)) :
    ∀ x ∈ subfield C ⊥, Good x → IsIntegral A x := by
  apply C.induction (fun H => ∀ x ∈ subfield C H, Good x → IsIntegral A x)
  · intro x hx hg
    obtain ⟨a,ha⟩ := C.base_surj ⟨x,hx⟩
    have he : algebraMap K Ω a = x := congrArg Subtype.val ha
    rw [← he] at hg ⊢
    exact hbase a hg
  · intro H χ ho _ z hz ih x hx hg
    obtain ⟨σ,ht,hn⟩ := conjugate_pair C hz ho hx
    exact Chart.trace_norm (ih _ ht (hadd hg (haut hg σ))) (ih _ hn (hmul hg (haut hg σ)))

end
end UnitDistance.Ihara.Genus
