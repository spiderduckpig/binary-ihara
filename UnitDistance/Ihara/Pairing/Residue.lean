module

public import UnitDistance.Ihara.Pairing.Windows
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Residue pairing and reversal of relative dimension

The coefficient of exponent -1 gives a perfect pairing on opposite
Laurent windows. Pair a lattice containing the lower cut with the upper
cut. The image on the first side is finite dimensional, so evaluation
on the second side surjects onto its dual.
-/

namespace UnitDistance.Ihara.Pairing
open _root_.Ihara.Index LaurentSeries HahnSeries Module LinearMap
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {k ι : Type} [Field k] [Fintype ι]

private theorem mul_constant (c : k) (x y : k⸨X⸩) :
    x * (c • y) = c • (x * y) := by
  rw [← single_zero_mul_eq_smul, ← single_zero_mul_eq_smul, mul_left_comm]

private theorem constant_mul (c : k) (x y : k⸨X⸩) :
    (c • x) * y = c • (x * y) := by
  rw [← single_zero_mul_eq_smul, ← single_zero_mul_eq_smul, mul_assoc]

def residue (k ι : Type) [Field k] [Fintype ι] :
    (ι → k⸨X⸩) →ₗ[k] (ι → k⸨X⸩) →ₗ[k] k where
  toFun x :=
    { toFun := fun y => (∑ i, x i * y i).coeff (-1)
      map_add' := by
        intro y z
        rw [← coeff_add]
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c y
        change _ = c • _
        rw [← coeff_smul]
        simp only [Pi.smul_apply, mul_constant, Finset.smul_sum] }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change (∑ i, (x i + y i) * z i).coeff (-1) =
      (∑ i, x i * z i).coeff (-1) + (∑ i, y i * z i).coeff (-1)
    simp only [add_mul, Finset.sum_add_distrib, coeff_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change (∑ i, (c • x i) * z i).coeff (-1) = c • (∑ i, x i * z i).coeff (-1)
    simp only [constant_mul, ← Finset.smul_sum, coeff_smul]

theorem residue_apply (x y : ι → k⸨X⸩) :
    residue k ι x y = (∑ i, x i * y i).coeff (-1) := rfl

theorem residue_comm (x y : ι → k⸨X⸩) : residue k ι x y = residue k ι y x := by
  simp only [residue_apply, mul_comm]

def polar (U : Submodule k (ι → k⸨X⸩)) : Submodule k (ι → k⸨X⸩) where
  carrier := {y | ∀ x ∈ U, residue k ι x y = 0}
  zero_mem' x _ := map_zero _
  add_mem' hy hz x hx := by rw [map_add, hy x hx, hz x hx, zero_add]
  smul_mem' c _ hy x hx := by rw [map_smul, hy x hx, smul_zero]

theorem polar_anti {U V : Submodule k (ι → k⸨X⸩)} (h : U ≤ V) :
    polar V ≤ polar U := fun _ hy x hx => hy x (h hx)

theorem polar_cut (n : ℤ) : polar (cut k ι n) = cut k ι (-n) := by
  classical
  apply le_antisymm
  · intro y hy i j hj
    let x : ι → k⸨X⸩ := fun l => if l = i then single (-1-j) 1 else 0
    have hx : x ∈ cut k ι n := by
      intro l a ha
      unfold x
      split
      · exact coeff_single_of_ne (by omega)
      rfl
    have e := hy x hx
    simp only [residue_apply, x, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, coeff_single_mul, one_mul] at e
    rwa [show (-1 : ℤ)-(-1-j) = j by omega] at e
  · intro y hy x hx
    rw [residue_apply, coeff_sum]
    apply Finset.sum_eq_zero
    intro i _
    rcases (mem_cut x n).mp hx i with e|h
    · rw [e, zero_mul]; rfl
    rcases (mem_cut y (-n)).mp hy i with e|g
    · rw [e, mul_zero]; rfl
    by_cases he : x i * y i = 0
    · rw [he]; rfl
    apply coeff_eq_zero_of_lt_order
    rw [order_mul (left_ne_zero_of_mul he) (right_ne_zero_of_mul he)]
    omega

theorem polar_jump {U : Submodule k (ι → k⸨X⸩)} {n : ℤ} {m : ℕ}
    (h : Jump (cut k ι n) U m) : Jump (polar U) (cut k ι (-n)) m := by
  let B := cut k ι (-n)
  let f := (residue k ι).domRestrict₁₂ U B
  have hk (x : U) : f.rangeRestrict x = 0 ↔ x.val ∈ cut k ι n := by
    have he : polar B = cut k ι n := by rw [show B = cut k ι (-n) from rfl, polar_cut, neg_neg]
    rw [← he]
    constructor
    · intro h0 z hz
      rw [residue_comm]
      exact LinearMap.congr_fun (show f x = 0 from congrArg Subtype.val h0) ⟨z,hz⟩
    · intro h0
      apply Subtype.ext
      apply LinearMap.ext
      intro z
      exact (residue_comm _ _).trans (h0 z.val z.property)
  let e := projectEquiv (A := cut k ι n) (B := U) (W := ↥(range f))
    f.rangeRestrict (range_eq_top.mp f.range_rangeRestrict) hk
  have := h.finite
  have : FiniteDimensional k (range f) :=
    .of_surjective e.toLinearMap e.surjective
  have hl : polar U ≤ B := by
    rw [show B = cut k ι (-n) from rfl, ← polar_cut]
    exact polar_anti h.le
  have hs : Function.Surjective (range f).subtype.flip :=
    (LinearMap.flip_surjective_iff₁ (K := k) (V₁ := ↥(range f)) (V₂ := ↥B)
      (B := (range f).subtype)).mpr (range f).injective_subtype
  have hd : FiniteDimensional k (Module.Dual k (range f)) :=
    Subspace.instModuleDualFiniteDimensional (K := k) (V := ↥(range f))
  refine Jump.realize (W := Module.Dual k (range f)) hl (range f).subtype.flip hs ?_ ?_
  · intro y
    constructor
    · intro hy x hx
      exact LinearMap.congr_fun hy (f.rangeRestrict ⟨x, hx⟩)
    · intro hy
      apply LinearMap.ext
      rintro ⟨_,x,rfl⟩
      exact hy x.val x.property
  · exact (Subspace.dual_finrank_eq (K := k) (V := ↥(range f))).trans (e.finrank_eq.symm.trans h.dim)

theorem polar_index {U : Submodule k (ι → k⸨X⸩)} {a : ℤ} {n : ℕ}
    (h : Rel U (standard k ι) a) (hl : cut k ι n ≤ U) :
    Rel (polar U) (standard k ι) (-a) := by
  obtain ⟨m,hm,he⟩ := ((deep n).rel.trans h.symm).as_jump hl
  have g := (polar_jump hm).rel.trans (poles n).rel.symm
  exact (show (m : ℤ) + -↑(Fintype.card ι * n) = -a by omega) ▸ g

theorem index_between {U : Submodule k (ι → k⸨X⸩)} {n m : ℕ}
    (hl : cut k ι n ≤ U) (hu : U ≤ cut k ι (-↑m)) :
    ∃ a : ℤ, Rel U (standard k ι) a := by
  obtain ⟨i, _, h, _, _⟩ := ((deep n).trans (poles m)).split hl hu
  exact ⟨_, h.rel.symm.trans (deep n).rel⟩

end
end UnitDistance.Ihara.Pairing
