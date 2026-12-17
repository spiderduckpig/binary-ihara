module

public import UnitDistance.BinaryTower.TenTail
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! Two distinct projected inertia spaces supply independent quadratic
relations. Work with all binary linear functionals on the residue field,
so no trace basis or explicit nondegeneracy certificate is needed. -/
namespace UnitDistance.BinaryTower.TenGrowth
open GroupAugmentation Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

abbrev Dir := Fin 7 → k

variable {F : Type} [Field F] [Algebra k F]

/-- Local leading coefficients of seven characters, extended linearly. -/
def coord (a : Fin 7 → F) : Dir →ₗ[k] F where
  toFun x := ∑ i, x i • a i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum,mul_smul]

/-- Apply a residue-field functional to the symmetric product matrix. -/
def form (a : Fin 7 → F) : Module.Dual k F →ₗ[k] Coeff 7 where
  toFun l ij := l (a ij.1 * a ij.2)
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

theorem contract (a : Fin 7 → F) (l : Module.Dual k F) (x : Dir) (j : Fin 7) :
    ∑ i, x i • form a l (i,j) = l (coord a x * a j) := by
  simp only [coord,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,smul_mul_assoc,
    map_sum,map_smul,form]

/-- Every nonzero functional detects every vector outside the kernel
of the coordinate map by pairing it with some generator. -/
theorem detect_zero {a : Fin 7 → F} (ha : Function.Surjective (coord a))
    {x : Dir} (hx : coord a x ≠ 0) {l : Module.Dual k F}
    (h : ∀ j, l (coord a x * a j) = 0) : l = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨y,hy⟩ := ha (z / coord a x)
  have hz : coord a x * coord a y = z := by rw [hy,mul_div_cancel₀ _ hx]
  change l z = 0
  rw [← hz]
  change l (coord a x * ∑ i, y i • a i) = 0
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,h,smul_zero,Finset.sum_const_zero]

theorem form_injective {a : Fin 7 → F} (ha : Function.Surjective (coord a)) :
    Function.Injective (form a) := by
  intro l r he
  obtain ⟨x,hx⟩ := ha 1
  have h0 : coord a x ≠ 0 := by rw [hx]; exact one_ne_zero
  apply sub_eq_zero.mp
  apply detect_zero ha h0
  intro j
  rw [← contract,map_sub,he,sub_self]
  simp

theorem separate {E : Type} [Field E] [Algebra k E] {a : Fin 7 → F} {b : Fin 7 → E} (hb : Function.Surjective (coord b))
    {x : Dir} (ha0 : coord a x = 0) (hb0 : coord b x ≠ 0) :
    Disjoint (LinearMap.range (form a)) (LinearMap.range (form b)) := by
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨l,rfl⟩ ⟨r,hr⟩
  have hz : r = 0 := by
    apply detect_zero hb hb0
    intro j
    rw [← contract,hr,contract,ha0,zero_mul,map_zero]
  rw [← hr,hz,map_zero]

variable {Q : Type} [Group Q]

/-- The coefficient of the high odd pole, tested on every functional
on the group algebra vanishing on the third augmentation power. -/
def PoleZero (v : Fin 7 → Q) (a : Fin 7 → F) : Prop :=
  ∀ l : Module.Dual k (A k Q), l ∈ (power k Q 3).dualAnnihilator →
    ∑ ij : Fin 7 × Fin 7, l (letter v ij.1 * letter v ij.2) • (a ij.1 * a ij.2) = 0

theorem relations {v : Fin 7 → Q} {a : Fin 7 → F} (h : PoleZero v a) :
    LinearMap.range (form a) ≤ (power k Q 3).comap (evaluate v) := by
  rintro _ ⟨p,rfl⟩
  change evaluate v (form a p) ∈ power k Q 3
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro l hl
  have hh := congrArg p (h l hl)
  rw [map_zero] at hh
  change l (∑ ij : Fin 7 × Fin 7, p (a ij.1 * a ij.2) •
    (letter v ij.1 * letter v ij.2)) = 0
  rw [map_sum]
  rw [map_sum] at hh
  apply Eq.trans _ hh
  apply Finset.sum_congr rfl
  intro ij _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

theorem rank_six [FiniteDimensional k F] (hd : finrank k F = 6)
    {a : Fin 7 → F} (ha : Function.Surjective (coord a)) :
    finrank k (LinearMap.range (form a)) = 6 := by
  rw [LinearMap.finrank_range_of_inj (form_injective ha),Subspace.dual_finrank_eq,hd]

/-- Count the actual relations in the ordered product presentation.
Any subspace E of the 49 coefficients evaluating into I³ saves dim E. -/
theorem degree_two [Fintype Q] {v : Fin 7 → Q}
    (hv : Subgroup.closure (Set.range v) = ⊤)
    (E : Submodule k (Coeff 7)) (hE : E ≤ (power k Q 3).comap (evaluate v)) :
    layer Q 2 + finrank k E ≤ 49 := by
  obtain ⟨C,hC⟩ := Submodule.exists_isCompl E
  have hd := Submodule.finrank_add_eq_of_isCompl hC
  have hw : finrank k (Coeff 7) = 49 := by
    rw [finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin]
  have hh : power k Q 2 ≤ C.map (evaluate v) ⊔ power k Q 3 := by
    intro x hx
    obtain ⟨_,⟨y,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp (second_span v hv hx)
    have hy : y ∈ E ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add,add_comm (evaluate v a),add_assoc]
    exact Submodule.mem_sup.mpr ⟨_,⟨_,hb,rfl⟩,_,(power k Q 3).add_mem (hE ha) hz,rfl⟩
  have hf := Submodule.finrank_sup_add_finrank_inf_eq (C.map (evaluate v)) (power k Q 3)
  have hm := Submodule.finrank_mono hh
  have hr := Submodule.finrank_map_le (evaluate v) C
  change finrank k (power k Q 2) - finrank k (power k Q 3) + finrank k E ≤ 49
  omega

/-- Two dyadic places with the stated pole identity and separated kernels
supply all twelve relations and the original bound of 37. -/
theorem two_places [Fintype Q] {E : Type} [Field E] [Algebra k E]
    [FiniteDimensional k F] [FiniteDimensional k E]
    (hd : finrank k F = 6) (he : finrank k E = 6)
    {v : Fin 7 → Q} (hv : Subgroup.closure (Set.range v) = ⊤)
    {a : Fin 7 → F} {b : Fin 7 → E}
    (ha : Function.Surjective (coord a)) (hb : Function.Surjective (coord b))
    {x : Dir} (ha0 : coord a x = 0) (hb0 : coord b x ≠ 0)
    (pa : PoleZero v a) (pb : PoleZero v b) :
    layer Q 1 ≤ 7 ∧ layer Q 2 ≤ 37 := by
  have hh := degree_two hv _ (sup_le (relations pa) (relations pb))
  have hs := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (form a)) (LinearMap.range (form b))
  rw [(separate hb ha0 hb0).eq_bot,finrank_bot,rank_six hd ha,rank_six he hb] at hs
  exact ⟨first_le v hv, by omega⟩

/-- For any collection of places, joint separation suffices. A single
map from seven directions into a six-dimensional field has a kernel. -/
theorem joint [Fintype Q] [FiniteDimensional k F] (hd : finrank k F = 6)
    {v : Fin 7 → Q} (hv : Subgroup.closure (Set.range v) = ⊤)
    {ι : Type} (i : ι) (a : ι → Fin 7 → F)
    (ha : ∀ r, Function.Surjective (coord (a r)))
    (hs : ∀ x, (∀ r, coord (a r) x = 0) → x = 0)
    (hp : ∀ r, PoleZero v (a r)) :
    layer Q 1 ≤ 7 ∧ layer Q 2 ≤ 37 := by
  have hn : ¬ Function.Injective (coord (a i)) := by
    intro h
    have hle := LinearMap.finrank_le_finrank_of_injective h
    rw [finrank_fintype_fun_eq_card,Fintype.card_fin,hd] at hle
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨y,z,he,hne⟩ := hn
  have h₁ : coord (a i) (y-z) = 0 := by rw [map_sub,he,sub_self]
  have h₂ : ¬ ∀ r, coord (a r) (y-z) = 0 :=
    fun h => hne (sub_eq_zero.mp (hs _ h))
  obtain ⟨j,hj⟩ := not_forall.mp h₂
  exact two_places hd hd hv (ha i) (ha j) h₁ hj (hp i) (hp j)

end
end UnitDistance.BinaryTower.TenGrowth