module

public import UnitDistance.Ihara.EulerTransfer
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# Separate coefficient lattices at a finite list of places

The scalar field, the affine coefficients and the local coefficient
spaces may differ. Only one local space needs an obstruction during
each of the five steps of the seed.
-/
namespace UnitDistance.Ihara
open Module LinearMap Triangular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure Lattices (k I M : Type) [Field k] [AddCommGroup M] [Module k M] where
  affine : Submodule k M
  whole : I → Submodule k M

namespace Lattices
variable {k I M R W N : Type} [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup R] [Module k R] [AddCommGroup W] [Module k W] [AddCommGroup N] [Module k N]
  (L : Lattices k I M)

abbrev Space := ∀ i, M ⧸ L.whole i

def parts : (I → M) →ₗ[k] L.Space :=
  LinearMap.pi fun i => (L.whole i).mkQ.comp (LinearMap.proj i)

theorem parts_zero (z : I → M) : L.parts z = 0 ↔ ∀ i, z i ∈ L.whole i :=
  ⟨fun h i => (Submodule.Quotient.mk_eq_zero _).mp (congrFun h i),
    fun h => funext fun i => (Submodule.Quotient.mk_eq_zero _).mpr (h i)⟩

theorem onto : Function.Surjective L.parts := by
  intro y
  choose x hx using fun i => (L.whole i).mkQ_surjective (y i)
  exact ⟨x,funext hx⟩

def copies : M →ₗ[k] (I → M) := LinearMap.pi fun _ => LinearMap.id

def principal : M →ₗ[k] L.Space := L.parts.comp copies

theorem kernel (z : M) : L.principal z = 0 ↔ ∀ i, z ∈ L.whole i :=
  L.parts_zero (fun _ => z)

def diagonal := copies (I:=I) |>.comp L.affine.subtype

def HasIndex (n : ℤ) := Euler (L.parts.comp L.diagonal) n

variable (L' : Lattices k I (M × M))

def join : (I → M) × (I → M) →ₗ[k] (I → M × M) where
  toFun z i := (z.1 i,z.2 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem join_surj : Function.Surjective (join (I:=I) (M:=M) (k:=k)) :=
  fun z => ⟨(fun i => (z i).1,fun i => (z i).2),rfl⟩

theorem double {n : ℤ} (old : L.HasIndex n) [FiniteDimensional k R]
    (j : I) (m : M →ₗ[k] R) (s : M →ₗ[k] M)
    (ha : ∀ z, z ∈ L'.affine ↔ z.1 ∈ L.affine ∧ z.2 ∈ L.affine)
    (hm : ∀ r, ∃ b ∈ L.whole j, m b = r)
    (hj : ∀ x y, (x,y) ∈ L'.whole j ↔ x+s y ∈ L.whole j ∧ m y = 0 ∧ y ∈ L.whole j)
    (ho : ∀ i, i ≠ j → ∀ x y, (x,y) ∈ L'.whole i ↔ x ∈ L.whole i ∧ y ∈ L.whole i) :
    L'.HasIndex (2*n + finrank k R) := by
  classical
  let a : L.affine × L.affine →ₗ[k] L'.affine :=
    (L.affine.subtype.prodMap L.affine.subtype).codRestrict L'.affine
      (fun z => (ha _).mpr ⟨z.1.property,z.2.property⟩)
  let shift : (I → M) →ₗ[k] (I → M) :=
    LinearMap.pi fun i => if i = j then s.comp (LinearMap.proj j) else 0
  let q := L'.parts.comp (join (k:=k))
  apply Euler.lattice L.parts (m.comp (LinearMap.proj j)) shift L.diagonal a
    (L'.parts.comp L'.diagonal) q _ L.onto _ (L'.onto.comp join_surj) _ _ old
  · constructor
    · intro u v he
      have h : (u.1.val,u.2.val) = (v.1.val,v.2.val) := congrArg Subtype.val he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · rintro ⟨⟨x,y⟩,hz⟩
      obtain ⟨hx,hy⟩ := (ha _).mp hz
      exact ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩
  · intro r
    obtain ⟨b,hb,he⟩ := hm r
    refine ⟨fun i => if i = j then b else 0,(L.parts_zero _).mpr ?_,?_⟩
    · intro i
      split
      · subst i; exact hb
      · exact zero_mem _
    · change m (if j = j then b else 0) = r
      simpa
  · intro x y
    change L'.parts (fun i => (x i,y i)) = 0 ↔
      L.parts (x+shift y) = 0 ∧ m (y j) = 0 ∧ L.parts y = 0
    rw [parts_zero,parts_zero,parts_zero]
    have hs : (x+shift y) j = x j + s (y j) := by simp [shift]
    have ht (i) (hi : i ≠ j) : (x+shift y) i = x i := by simp [shift,hi]
    constructor
    · intro h
      obtain ⟨hx,hm',hy⟩ := (hj _ _).mp (h j)
      refine ⟨fun i => ?_,hm',fun i => ?_⟩
      · by_cases hi : i = j
        · rw [hi,hs]; exact hx
        · rw [ht i hi]; exact ((ho i hi _ _).mp (h i)).1
      · by_cases hi : i = j
        · rw [hi]; exact hy
        · exact ((ho i hi _ _).mp (h i)).2
    · rintro ⟨hx,hm',hy⟩ i
      by_cases hi : i = j
      · subst i
        exact (hj _ _).mpr ⟨hs ▸ hx j,hm',hy j⟩
      · exact (ho i hi _ _).mpr ⟨ht i hi ▸ hx i,hy i⟩
  · exact fun _ _ => rfl

theorem realize {n : ℤ} (h : L.HasIndex n) (f : N →ₗ[k] W)
    (a : L.affine →ₗ[k] N) (ha : Function.Bijective a)
    (q : (I → M) →ₗ[k] W) (hq : Function.Surjective q)
    (he : ∀ z, q z = 0 ↔ ∀ i, z i ∈ L.whole i)
    (hd : ∀ x, q (L.diagonal x) = f (a x)) : Euler f n := by
  obtain ⟨e,h₁⟩ := same_quotient L.parts q L.onto hq
    (fun z => (L.parts_zero z).trans (he z).symm)
  exact Euler.transfer h f a ha e fun x => (h₁ _).trans (hd _)

end Lattices
end
end UnitDistance.Ihara
