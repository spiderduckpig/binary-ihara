module

public import UnitDistance.Ihara.FiberExistence
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

/-!
# Residue fields of the specified degrees

The simultaneous Frobenius periods define the actual finite coefficient
fields. The entire orbit separation statement descends to those fields.
-/
namespace UnitDistance.Ihara.Seed
open Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [CharP K 2]

def fixed (K : Type) [Field K] [CharP K 2] (n : ℕ) : Subfield K :=
  (iterateFrobenius K 2 n).eqLocusField (RingHom.id K)

@[simp] theorem mem_fixed {a : K} {n : ℕ} :
    a ∈ fixed K n ↔ a^(2^n : ℕ) = a := Iff.rfl

theorem fixed_card (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    {n : ℕ} (hn : n ≠ 0) : Nat.card (fixed K n) = 2^n := by
  let p := (X^(2^n : ℕ) - X : K[X])
  have hp : p ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ hn (by decide : 1 < 2)
  have hc : (fixed K n : Set K) = p.rootSet K := by
    ext x
    rw [mem_rootSet_of_ne hp]
    change x ^ (2^n : ℕ) = x ↔ _
    simp [p,sub_eq_zero]
  have hs : p.Separable := galois_poly_separable 2 _ (dvd_pow (dvd_refl 2) hn)
  have hz : (p.map (algebraMap K K)).Splits := IsAlgClosed.splits _
  have hdeg : p.natDegree = 2^n :=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ hn (by decide : 1 < 2)
  change Nat.card ↥(fixed K n : Set K) = _
  rw [hc,Nat.card_eq_fintype_card,card_rootSet_eq_natDegree hs hz,hdeg]

theorem fixed_finite (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    {n : ℕ} (hn : n ≠ 0) : Finite (fixed K n) :=
  (Nat.card_pos_iff.mp (by rw [fixed_card K hn]; exact pow_pos (by decide : 0 < 2) _ : 0 < Nat.card (fixed K n))).2

def Row.restrict {n : ℕ} (r : Row K) (h : r.fr n = r) : Row (fixed K n) where
  x := ⟨r.x,congrArg Row.x h⟩
  w := ⟨r.w,congrArg Row.w h⟩
  ze := ⟨r.ze,congrArg Row.ze h⟩
  z0 := ⟨r.z0,congrArg Row.z0 h⟩
  z1 := ⟨r.z1,congrArg Row.z1 h⟩
  z2 := ⟨r.z2,congrArg Row.z2 h⟩

def Row.extend (S : Subfield K) (r : Row S) : Row K where
  x := r.x
  w := r.w
  ze := r.ze
  z0 := r.z0
  z1 := r.z1
  z2 := r.z2

theorem Row.restrict_valid {n : ℕ} {r : Row K} (h : r.Valid) (hp : r.fr n = r) :
    (r.restrict hp).Valid := by
  refine ⟨fun he => h.1 (congrArg Subtype.val he),Subtype.ext h.2.1,
    Subtype.ext h.2.2.1,Subtype.ext h.2.2.2.1,Subtype.ext h.2.2.2.2.1,Subtype.ext h.2.2.2.2.2⟩

theorem Fiber.restrict {I : Type} {n : ℕ} {r : I → Row K} (h : Fiber r n) :
    Fiber (fun i => (r i).restrict (h.period i)) n := by
  refine ⟨fun i => Row.restrict_valid (h.valid i) (h.period i),?_,?_⟩
  · intro i
    exact Row.ext (Subtype.ext (congrArg Row.x (h.period i)))
      (Subtype.ext (congrArg Row.w (h.period i))) (Subtype.ext (congrArg Row.ze (h.period i)))
      (Subtype.ext (congrArg Row.z0 (h.period i))) (Subtype.ext (congrArg Row.z1 (h.period i)))
      (Subtype.ext (congrArg Row.z2 (h.period i)))
  · intro i j m hm he
    exact h.separate i j m hm (congrArg (Row.extend (fixed K n)) he)

end
end UnitDistance.Ihara.Seed
