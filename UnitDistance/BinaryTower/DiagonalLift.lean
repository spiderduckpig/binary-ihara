module

public import UnitDistance.BinaryTower.Diagonal

@[expose] public section

/-! Left stability of local rows lets us multiply in the second coordinate.
The first surviving coefficient is the induced row itself. -/
namespace UnitDistance.BinaryTower.Induce
open GroupAugmentation Module Finset
open TenGrowth (k layer)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

variable {U G : Type} [Group U] [Group G] {d : ℕ}
def Stable (L : Submodule k (Vec d U)) : Prop :=
  ∀ u : U, ∀ x ∈ L, (fun j => delta k u * x j) ∈ L

def left (a : A k U) : A k U →ₗ[k] A k U where
  toFun x := a*x
  map_add' _ _ := mul_add ..
  map_smul' _ _ := mul_smul_comm ..

def shift (a : A k U) (z : Grid d U G) : Grid d U G where
  toFun φ := z (φ.comp (left a))
  map_add' φ ψ := by rw [LinearMap.add_comp,map_add]
  map_smul' c φ := by rw [LinearMap.smul_comp,map_smul]; rfl

theorem shift_add (a b : A k U) (z : Grid d U G) :
    shift (a+b) z = shift a z + shift b z := by
  apply LinearMap.ext; intro φ
  have he : φ.comp (left (a+b)) = φ.comp (left a) + φ.comp (left b) := by
    apply LinearMap.ext; intro x
    change φ ((a+b)*x) = φ (a*x) + φ (b*x)
    rw [add_mul,map_add]
  exact (congrArg z he).trans (map_add ..)

theorem shift_smul (c : k) (a : A k U) (z : Grid d U G) :
    shift (c • a) z = c • shift a z := by
  apply LinearMap.ext; intro φ
  have he : φ.comp (left (c • a)) = c • φ.comp (left a) := by
    apply LinearMap.ext; intro x
    change φ ((c • a)*x) = c • φ (a*x)
    rw [smul_mul_assoc,map_smul]
  exact (congrArg z he).trans (map_smul ..)

variable (f : U →* G)

theorem translate (φ : Form U) (u : U) (x : A k U) :
    read f φ (delta k u * x) = delta k (f u) * read f (φ.comp (left (delta k u))) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,mul_add]
  | single g c =>
    rw [show MonoidAlgebra.single g c = c • delta k g by simp [delta]]
    simp only [mul_smul_comm,map_smul,delta_mul,read_delta,LinearMap.comp_apply,
      left,LinearMap.coe_mk,AddHom.coe_mk,map_mul]

theorem shifted (u : U) (b : A k G) (x : Vec d U) :
    shift (delta k u) (twist f d b x) =
      twist f d (b * delta k (f u)⁻¹) (fun r => delta k u * x r) := by
  apply LinearMap.ext; intro φ; funext j
  change b * read f (φ.comp (left (delta k u))) (x j) =
    b * delta k (f u)⁻¹ * read f φ (delta k u * x j)
  rw [translate,← mul_assoc, mul_assoc b,delta_mul,inv_mul_cancel,delta_one,mul_one]

theorem shift_mem {L : Submodule k (Vec d U)} (hl : Stable L)
    (b : A k G) {x : Vec d U} (hx : x ∈ L) (a : A k U) :
    shift a (twist f d b x) ∈ bundle f ⊤ L := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    have he : shift (0 : A k U) (twist f d b x) = 0 := by
      simpa only [zero_smul] using shift_smul (0 : k) (0 : A k U) (twist f d b x)
    rw [he]; exact Submodule.zero_mem _
  | add a b ha hb => rw [shift_add]; exact Submodule.add_mem _ ha hb
  | single u c =>
    rw [show MonoidAlgebra.single u c = c • delta k u by simp [delta],shift_smul,shifted]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨_,trivial,_,hl u x hx,rfl⟩)

theorem leading {i : ℕ} {a : A k U} (ha : a ∈ power k U i) {φ : Form U}
    (hφ : power k U (i+1) ≤ LinearMap.ker φ) (x : A k U) :
    read f (φ.comp (left a)) x = φ a • induced k U f x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy,map_add,smul_add]
  | single u c =>
    have ht := LinearMap.mem_ker.mp
      (hφ (mul_mem_succ k U ha (by simp : augmentation k U (delta k u - 1) = 0)))
    rw [mul_sub,mul_one,map_sub,sub_eq_zero] at ht
    rw [show MonoidAlgebra.single u c = c • delta k u by simp [delta],map_smul,
      read_delta,LinearMap.comp_apply,show left a (delta k u) = a*delta k u from rfl,
      ht,map_smul,induced_delta,smul_comm c (φ a)]

theorem realize {L : Submodule k (Vec d U)} (hl : Stable L)
    {i : ℕ} {a : A k U} (ha : a ∈ power k U i) {y : Vec d G} (hy : y ∈ extended f L) :
    ∃ z ∈ bundle f ⊤ L, ∀ φ : Form U, power k U (i+1) ≤ LinearMap.ker φ →
      z φ = φ a • y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b,x,hx,rfl⟩ := hy
    refine ⟨_,shift_mem f hl b hx a,?_⟩
    intro φ hφ; funext j
    change b * read f (φ.comp (left a)) (x j) = φ a • (b * induced k U f (x j))
    rw [leading f ha hφ,mul_smul_comm]
  | zero => exact ⟨0,Submodule.zero_mem _,fun _ _ => (smul_zero _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨z,hz,he⟩ := hx
    obtain ⟨w,hw,hf⟩ := hy
    exact ⟨z+w,Submodule.add_mem _ hz hw,fun φ hφ => by
      rw [LinearMap.add_apply,he φ hφ,hf φ hφ,smul_add]⟩
  | smul c x _ hx =>
    obtain ⟨z,hz,he⟩ := hx
    exact ⟨c • z,Submodule.smul_mem _ c hz,fun φ hφ => by
      rw [LinearMap.smul_apply,he φ hφ,smul_comm c]⟩

end
end UnitDistance.BinaryTower.Induce
