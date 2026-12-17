module

public import UnitDistance.BinaryTower.TenQuadratic

@[expose] public section

/-! Recover the seven characters directly from the first layer. The
quadratic defect of a functional on the group algebra then has a
canonical formula in these characters, even after restriction. -/
namespace UnitDistance.BinaryTower.TenGrowth
open GroupAugmentation Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Descent

variable {Q : Type} [Group Q] (v : Fin 7 → Q)

def diff (g : Q) := delta k g - 1

theorem diff_mem (g : Q) : diff g ∈ power k Q 1 := by simp [power_one,diff]

theorem diff_mul (g h : Q) : diff (g*h) = diff g + diff h + diff g * diff h := by
  unfold diff
  rw [← delta_mul]
  noncomm_ring

def letters : Dir →ₗ[k] A k Q where
  toFun c := ∑ i, c i • letter v i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum,mul_smul]

def unit (i : Fin 7) : Dir := fun j => if j = i then 1 else 0

theorem letters_unit (i : Fin 7) : letters v (unit i) = diff (v i) := by
  simp [letters,unit,ite_smul,letter,diff]

theorem span_first (hv : Subgroup.closure (Set.range v) = ⊤) :
    power k Q 1 ≤ LinearMap.range (letters v) ⊔ power k Q 2 := by
  apply (first_span v hv).trans
  refine sup_le_sup ?_ le_rfl
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨unit i,letters_unit v i⟩

/-- A full first layer makes linear coordinates unique modulo I². -/
theorem unique [Fintype Q] (hv : Subgroup.closure (Set.range v) = ⊤)
    (h7 : layer Q 1 = 7) {x y : Dir}
    (h : letters v x - letters v y ∈ power k Q 2) : x = y := by
  have h₁ := Submodule.finrank_mono (span_first v hv)
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (letters v)) (power k Q 2)
  have h₃ := (letters v).finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at h₃
  change finrank k (power k Q 1) - finrank k (power k Q 2) = 7 at h7
  have hker : LinearMap.ker (letters v) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hint : LinearMap.range (letters v) ⊓ power k Q 2 = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  apply LinearMap.ker_eq_bot.mp hker
  apply sub_eq_zero.mp
  have hm : letters v x - letters v y ∈ LinearMap.range (letters v) ⊓ power k Q 2 :=
    ⟨⟨x-y,map_sub _ _ _⟩,h⟩
  rwa [hint,Submodule.mem_bot] at hm

/-- Coordinate characters on a finite quotient, normalized on v. -/
structure Coordinates where
  χ : Q → Dir
  add : ∀ g h, χ (g*h) = χ g + χ h
  basis : ∀ i, χ (v i) = unit i
  approx : ∀ g, diff g - letters v (χ g) ∈ power k Q 2

theorem coordinates [Fintype Q] (hv : Subgroup.closure (Set.range v) = ⊤)
    (h7 : layer Q 1 = 7) : Nonempty (Coordinates v) := by
  have lift (g : Q) : ∃ x, diff g - letters v x ∈ power k Q 2 := by
    obtain ⟨_,⟨x,rfl⟩,y,hy,he⟩ := Submodule.mem_sup.mp (span_first v hv (diff_mem g))
    exact ⟨x,by rw [← he,add_sub_cancel_left]; exact hy⟩
  choose χ hχ using lift
  refine ⟨⟨χ,?_,?_,hχ⟩⟩
  · intro g h
    apply unique v hv h7
    have ht := (power k Q 2).sub_mem ((power k Q 2).add_mem
      ((power k Q 2).add_mem (hχ g) (hχ h))
      (mul_mem_add k Q (diff_mem g) (diff_mem h))) (hχ (g*h))
    rw [map_add]
    rw [diff_mul] at ht
    convert ht using 1
    abel
  · intro i
    symm
    apply unique v hv h7
    rw [letters_unit]
    exact hχ _

def matrix (l : Module.Dual k (A k Q)) : Coeff 7 :=
  fun ij => l (letter v ij.1 * letter v ij.2)

theorem eval_product (l : Module.Dual k (A k Q)) (x y : Dir) :
    l (letters v x * letters v y) =
      ∑ ij : Fin 7 × Fin 7, matrix v l ij * y ij.2 * x ij.1 := by
  rw [Fintype.sum_prod_type]
  simp only [letters,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm,map_sum,map_smul,smul_eq_mul,matrix]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Modulo I³ the difference of the two products vanishes. -/
theorem quadratic (c : Coordinates v) (l : Module.Dual k (A k Q))
    (hl : l ∈ (power k Q 3).dualAnnihilator) (g h : Q) :
    l (diff (g*h)) = l (diff g) + l (diff h) +
      ∑ ij : Fin 7 × Fin 7, matrix v l ij * c.χ h ij.2 * c.χ g ij.1 := by
  have hmem : letters v (c.χ g) ∈ power k Q 1 := by
    have ht := (power k Q 1).sub_mem (diff_mem g) (power_succ_le k Q 1 (c.approx g))
    rwa [sub_sub_cancel] at ht
  have ht : diff g * diff h - letters v (c.χ g) * letters v (c.χ h) ∈ power k Q 3 := by
    have hm := (power k Q 3).add_mem (mul_mem_add k Q (c.approx g) (diff_mem h))
      (mul_mem_add k Q hmem (c.approx h))
    rwa [sub_mul,mul_sub,sub_add_sub_cancel] at hm
  have he := ((power k Q 3).mem_dualAnnihilator l).mp hl _ ht
  rw [map_sub,sub_eq_zero] at he
  rw [diff_mul,map_add,map_add,he,eval_product]

end Descent

end
end UnitDistance.BinaryTower.TenGrowth