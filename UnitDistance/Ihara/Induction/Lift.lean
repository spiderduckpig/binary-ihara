module

public import UnitDistance.Ihara.Induction.Diagonal

@[expose] public section

/-!
# Lifting local augmentation layers

The left action on the group coordinate pulls back across the twist.
For each class a in the ith augmentation layer and each extended row y we
therefore obtain a lift with leading term y ⊗ a. This is the layerwise
Nakayama argument of BinaryTower.DiagonalLift for a general target B.
-/

namespace UnitDistance.Ihara.Induction
open GroupAugmentation Ranks Module Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {k P B ι : Type} [Field k] [Group P] [Ring B] [Algebra k B]

def LeftStable (L : Submodule k (ι → A k P)) : Prop :=
  ∀ u : P, ∀ x ∈ L, (fun j => delta k u * x j) ∈ L

def left (a : A k P) : A k P →ₗ[k] A k P where
  toFun x := a*x
  map_add' _ _ := mul_add ..
  map_smul' _ _ := mul_smul_comm ..

def shift (a : A k P) (z : Grid k P B ι) : Grid k P B ι where
  toFun φ := z (φ.comp (left a))
  map_add' φ ψ := by rw [LinearMap.add_comp,map_add]
  map_smul' c φ := by rw [LinearMap.smul_comp,map_smul]; rfl

theorem shift_add (a b : A k P) (z : Grid k P B ι) :
    shift (a+b) z = shift a z + shift b z := by
  apply LinearMap.ext; intro φ
  have he : φ.comp (left (a+b)) = φ.comp (left a) + φ.comp (left b) := by
    apply LinearMap.ext; intro x
    change φ ((a+b)*x) = φ (a*x) + φ (b*x)
    rw [add_mul,map_add]
  exact (congrArg z he).trans (map_add ..)

theorem shift_smul (c : k) (a : A k P) (z : Grid k P B ι) :
    shift (c • a) z = c • shift a z := by
  apply LinearMap.ext; intro φ
  have he : φ.comp (left (c • a)) = c • φ.comp (left a) := by
    apply LinearMap.ext; intro x
    change φ ((c • a)*x) = c • φ (a*x)
    rw [smul_mul_assoc,map_smul]
  exact (congrArg z he).trans (map_smul ..)

theorem translate (φ : Form k P) (u : P) (x : A k P) :
    inspect φ (delta k u * x) = delta k u * inspect (φ.comp (left (delta k u))) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,mul_add]
  | single g c =>
    rw [show MonoidAlgebra.single g c = c • delta k g by simp [delta]]
    simp only [mul_smul_comm,map_smul,delta_mul,inspect_delta,LinearMap.comp_apply,
      left,LinearMap.coe_mk,AddHom.coe_mk]

theorem leading {i : ℕ} {a : A k P} (ha : a ∈ power k P i) {φ : Form k P}
    (hφ : power k P (i+1) ≤ LinearMap.ker φ) (x : A k P) :
    inspect (φ.comp (left a)) x = φ a • x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy,smul_add]
  | single u c =>
    have ht := LinearMap.mem_ker.mp
      (hφ (mul_mem_succ k P ha (by simp : augmentation k P (delta k u - 1) = 0)))
    rw [mul_sub,mul_one,map_sub,sub_eq_zero] at ht
    rw [show MonoidAlgebra.single u c = c • delta k u by simp [delta],map_smul,
      inspect_delta,LinearMap.comp_apply,show left a (delta k u) = a*delta k u from rfl,
      ht,smul_comm c (φ a)]

variable (ρ : A k P →ₐ[k] B)

theorem shifted (u : P) (b : B) (x : ι → A k P) :
    shift (delta k u) (twist ρ b x) =
      twist ρ (b * ρ (delta k u⁻¹)) (fun r => delta k u * x r) := by
  apply LinearMap.ext; intro φ; funext j
  change b * ρ (inspect (φ.comp (left (delta k u))) (x j)) =
    b * ρ (delta k u⁻¹) * ρ (inspect φ (delta k u * x j))
  rw [translate,map_mul,← mul_assoc,mul_assoc b,← map_mul,delta_mul,inv_mul_cancel,
    delta_one,map_one,mul_one]

theorem shift_mem {L : Submodule k (ι → A k P)} (hl : LeftStable L)
    (b : B) {x : ι → A k P} (hx : x ∈ L) (a : A k P) :
    shift a (twist ρ b x) ∈ bundle ρ ⊤ L := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    have he : shift (0 : A k P) (twist ρ b x) = 0 := by
      simpa only [zero_smul] using shift_smul (0 : k) (0 : A k P) (twist ρ b x)
    rw [he]; exact Submodule.zero_mem _
  | add a b ha hb => rw [shift_add]; exact Submodule.add_mem _ ha hb
  | single u c =>
    rw [show MonoidAlgebra.single u c = c • delta k u by simp [delta],shift_smul,shifted]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨_,trivial,_,hl u x hx,rfl⟩)

theorem realize {L : Submodule k (ι → A k P)} (hl : LeftStable L)
    {i : ℕ} {a : A k P} (ha : a ∈ power k P i) {y : ι → B} (hy : y ∈ extended ρ L) :
    ∃ z ∈ bundle ρ ⊤ L, ∀ φ : Form k P, power k P (i+1) ≤ LinearMap.ker φ →
      z φ = φ a • y := by
  let T : Submodule k (ι → B) :=
    { carrier := {v | ∃ z ∈ bundle ρ ⊤ L, ∀ φ : Form k P, power k P (i+1) ≤ LinearMap.ker φ →
          z φ = φ a • v}
      zero_mem' := ⟨0,Submodule.zero_mem _,fun _ _ => (smul_zero _).symm⟩
      add_mem' := by
        rintro x y ⟨z,hz,he⟩ ⟨w,hw,hf⟩
        exact ⟨z+w,Submodule.add_mem _ hz hw,fun φ hφ => by
          rw [LinearMap.add_apply,he φ hφ,hf φ hφ,smul_add]⟩
      smul_mem' := by
        rintro c x ⟨z,hz,he⟩
        exact ⟨c • z,Submodule.smul_mem _ c hz,fun φ hφ => by
          rw [LinearMap.smul_apply,he φ hφ,smul_comm c]⟩ }
  suffices h : extended ρ L ≤ T from h hy
  refine iSup₂_le ?_
  rintro x hx _ ⟨b,rfl⟩
  refine ⟨_,shift_mem ρ hl b hx a,?_⟩
  intro φ hφ; funext j
  change b * ρ (inspect (φ.comp (left a)) (x j)) = φ a • (b * ρ (x j))
  rw [leading ha hφ,map_smul,mul_smul_comm]

variable {J : Type*}

theorem rows_stable (r : J → ι → A k P) :
    LeftStable (⨆ j, row k (r j)) := by
  intro u x hx
  induction hx using Submodule.iSup_induction' with
  | mem j y hy =>
    obtain ⟨a,rfl⟩ := hy
    apply Submodule.mem_iSup_of_mem j
    refine ⟨delta k u * a,?_⟩
    funext i
    exact mul_assoc _ _ _
  | zero =>
    simp only [Pi.zero_apply,mul_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply,mul_add]
    exact Submodule.add_mem _ hx hy

theorem extended_rows (r : J → ι → A k P) :
    extended ρ (⨆ j, row k (r j)) = ⨆ j, row k (ρ ∘ r j) := by
  apply le_antisymm
  · refine iSup₂_le ?_
    rintro x hx _ ⟨b,rfl⟩
    induction hx using Submodule.iSup_induction' with
    | mem j y hy =>
      obtain ⟨a,rfl⟩ := hy
      apply Submodule.mem_iSup_of_mem j
      refine ⟨b * ρ a,?_⟩
      funext i
      change b * ρ a * ρ (r j i) = b * ρ (a * r j i)
      rw [map_mul,mul_assoc]
    | zero =>
      change (fun _ : ι => b * ρ 0) ∈ _
      rw [map_zero,mul_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      change (fun i => b * ρ (x i + y i)) ∈ _
      simp only [map_add,mul_add]
      exact Submodule.add_mem _ hx hy
  · refine iSup_le ?_
    intro j
    have hj : r j ∈ ⨆ l, row k (r l) := by
      apply Submodule.mem_iSup_of_mem j
      exact ⟨1,funext fun i => one_mul (r j i)⟩
    exact le_iSup₂_of_le (r j) hj le_rfl

end
end UnitDistance.Ihara.Induction
