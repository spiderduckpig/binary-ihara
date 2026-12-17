module

public import UnitDistance.GroupAugmentationNilpotence
public import UnitDistance.BinaryTower.TwistedKernel
public import UnitDistance.GroupAugmentationGenerators
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Truncated augmentation growth with six generators modulo a subgroup

All estimates are in the actual group algebra. No adapted basis for
the kernel or the quotient is needed.
-/
namespace UnitDistance.BinaryTower.SixGrowth
open GroupAugmentation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
abbrev k := ZMod 2

variable {G : Type} [Group G] [Fintype G] (N : Subgroup G) (u : Fin 6 → G)

def reps : Finset (A k G) := Finset.univ.image fun h : N => delta k (h:G)

def words : ℕ → Finset (A k G)
  | 0 => ∅
  | n+1 => reps N ∪ (words n ×ˢ Finset.univ).image
      (fun p => p.1 * (delta k (u p.2)-1))

def space (n : ℕ) : Submodule k (A k G) :=
  Submodule.span k (words N u n : Set (A k G)) ⊔ power k G n

theorem size (n : ℕ) : (words N u n).card*5 + Nat.card N ≤ Nat.card N*6^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have hc := (Finset.card_union_le (reps N) ((words N u n ×ˢ Finset.univ).image
      (fun p => p.1 * (delta k (u p.2)-1)))).trans
      (Nat.add_le_add (show (reps N).card ≤ Fintype.card N from Finset.card_image_le.trans
        (by rw [Finset.card_univ])) Finset.card_image_le)
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin,← Nat.card_eq_fintype_card] at hc
    rw [words,pow_succ,← mul_assoc]
    omega

theorem push {a : A k G} {n : ℕ} (ha : a ∈ space N u n) (i : Fin 6) :
    a * (delta k (u i)-1) ∈ space N u (n+1) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp ha
  rw [add_mul]
  apply Submodule.mem_sup.mpr
  refine ⟨_,?_,_,mul_mem_succ k G hy (b:=delta k (u i)-1) (by simp),rfl⟩
  clear ha
  induction hx using Submodule.span_induction with
  | mem x hx =>
    apply Submodule.subset_span
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(x,i),Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩,rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

def Generates : Prop := ∀ g : G, ∃ h : N, ∃ w : List (Fin 6), g=(h:G)*(w.map u).prod

theorem full (h : Generates N u) (n : ℕ) (g : G) : delta k g ∈ space N u n := by
  induction n generalizing g with
  | zero => simp [space]
  | succ n ih =>
    obtain ⟨a,w,rfl⟩ := h g
    induction w using List.reverseRecOn with
    | nil =>
      rw [List.map_nil,List.prod_nil,mul_one]
      apply Submodule.mem_sup_left
      apply Submodule.subset_span
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
    | append_singleton w i hw =>
      have hm := (space N u _).add_mem (push N u (ih ((a:G)*(w.map u).prod)) i) hw
      rw [mul_sub,mul_one,sub_add_cancel,delta_mul] at hm
      simpa only [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
        mul_assoc] using hm

theorem space_top (h : Generates N u) (n : ℕ) : space N u n = ⊤ := by
  apply top_unique
  intro a ha
  clear ha
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | single g c =>
    have he : MonoidAlgebra.single g c = c • delta k g := by simp [delta]
    rw [he]
    exact Submodule.smul_mem _ c (full N u h n g)

def layer (G : Type) [Group G] (n : ℕ) : ℕ :=
  Module.finrank k (power k G n) - Module.finrank k (power k G (n+1))

theorem upper (h : Generates N u) (n : ℕ) :
    layer G n ≤ 2 * Nat.card N * 6^n := by
  let S := Submodule.span k (words N u (n+1) : Set (A k G))
  have hs : Module.finrank k S ≤ (words N u (n+1)).card :=
    finrank_span_finset_le_card _
  have hle := Submodule.finrank_sup_add_finrank_inf_eq S (power k G (n+1))
  have he : S ⊔ power k G (n+1) = ⊤ := space_top N u h _
  rw [he] at hle
  have hm := Submodule.finrank_mono (le_top : power k G n ≤ ⊤)
  have hf := size N u (n+1)
  rw [pow_succ,← mul_assoc] at hf
  rw [layer,mul_assoc]
  omega

end
end UnitDistance.BinaryTower.SixGrowth
