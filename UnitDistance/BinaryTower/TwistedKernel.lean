module

public import UnitDistance.BinaryTower.Involutions

@[expose] public section

/-!
# The finite quotient where conjugation acts trivially

The kernel is bounded solely by the number of distinct conjugates,
uniformly in the field degree.
-/
namespace UnitDistance.BinaryTower.Involutions
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

variable {G A : Type*} [Group G] [Group A] [Fintype G] (f : G →* A) (j : A)

def twist (g : G) := (f g)⁻¹*j*f g
def orbit : Finset A := Finset.univ.image (twist f j)
def kernel : Subgroup G := (Subgroup.closure (orbit f j : Set A)).comap f

theorem twisted {a : A} : a ∈ orbit f j ↔ ∃ g, twist f j g = a := by
  simp only [orbit,Finset.mem_image,Finset.mem_univ,true_and]

theorem move {a : A} (ha : a ∈ orbit f j) (g : G) :
    (f g)⁻¹*a*f g ∈ orbit f j := by
  obtain ⟨u,rfl⟩ := (twisted f j).mp ha
  exact (twisted f j).mpr ⟨u*g,by simp [twist,mul_assoc]⟩

theorem self : j ∈ orbit f j := (twisted f j).mpr ⟨1,by simp [twist]⟩

theorem normal : (kernel f j).Normal := by
  refine ⟨fun x hx g => ?_⟩
  change f x ∈ Subgroup.closure (orbit f j : Set A) at hx
  change f _ ∈ Subgroup.closure (orbit f j : Set A)
  rw [map_mul,map_mul,map_inv]
  suffices ∀ a ∈ Subgroup.closure (orbit f j : Set A),
      f g*a*(f g)⁻¹ ∈ Subgroup.closure (orbit f j : Set A) from this _ hx
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    apply Subgroup.subset_closure
    simpa only [Finset.mem_coe,map_inv,inv_inv] using move f j ha g⁻¹
  | one => simp
  | mul a b _ _ ha hb =>
    simpa [mul_assoc] using Subgroup.mul_mem _ ha hb
  | inv a _ ha =>
    simpa [mul_assoc] using Subgroup.inv_mem _ ha

variable {j} (hj : j*j = 1) (hn : ∀ g, ∃ y, f y = j*f g*j)

include hj hn in
theorem stable : Closed (orbit f j) where
  square := by
    intro a ha
    obtain ⟨g,rfl⟩ := (twisted f j).mp ha
    simp only [twist,mul_assoc,mul_inv_cancel_left]
    rw [← mul_assoc j j,hj,one_mul,inv_mul_cancel]
  stable := by
    intro a ha b hb
    obtain ⟨g,rfl⟩ := (twisted f j).mp ha
    have hd := move f j hb g⁻¹
    obtain ⟨u,hu⟩ := (twisted f j).mp hd
    rw [map_inv,inv_inv] at hu
    obtain ⟨y,hy⟩ := hn u
    have hinv : j⁻¹ = j := inv_eq_of_mul_eq_one_right hj
    have hh : twist f j y = j*(f g*b*(f g)⁻¹)*j := by
      rw [← hu,twist,hy,mul_inv_rev,mul_inv_rev,hinv,twist]
      simp only [mul_assoc]
      rw [← mul_assoc j j,hj,one_mul]
    have hh' := move f j ((twisted f j).mpr ⟨y,hh⟩) g
    simpa only [twist,mul_assoc] using hh'

include hj hn in
theorem kernel_bound (hf : Function.Injective f) :
    Nat.card (kernel f j) ≤ ((orbit f j).card+1)^(orbit f j).card := by
  let S := orbit f j
  let v : kernel f j → ↥(words S S.card) := fun x =>
    ⟨f x,cover (stable f hj hn) x.property⟩
  have hi : Function.Injective v := fun a b h => Subtype.ext (hf (congrArg Subtype.val h))
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
    (Nat.card_le_card_of_injective v hi).trans (by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      exact size S S.card : Nat.card ↥(words S S.card) ≤ (S.card+1)^S.card)

theorem diff_mem {x y : G} (he : f y = j*f x*j) : x⁻¹*y ∈ kernel f j := by
  change f _ ∈ Subgroup.closure (orbit f j : Set A)
  rw [map_mul,map_inv,he,← mul_assoc,← mul_assoc]
  exact Subgroup.mul_mem _ (Subgroup.subset_closure ((twisted f j).mpr ⟨x,rfl⟩))
    (Subgroup.subset_closure (self f j))

end
end UnitDistance.BinaryTower.Involutions
