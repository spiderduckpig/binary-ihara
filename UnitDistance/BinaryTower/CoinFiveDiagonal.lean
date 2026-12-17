module

public import UnitDistance.BinaryTower.TenTail
public import UnitDistance.BinaryTower.FilteredCosts
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-! Quadratic symmetric rows in characteristic two. The diagonal after substitution
is the linear image of the original diagonal, so each loss of a first-layer
direction can cost at most one dimension of detected quadratic relations. -/
namespace UnitDistance.BinaryTower.CoinFive
open GroupAugmentation Module
open TenGrowth (k layer Coeff letter evaluate)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Finset
variable {m d : ℕ}

abbrev Vec (m : ℕ) := Fin m → k

def diagonal (m : ℕ) : Coeff m →ₗ[k] Vec m where
  toFun a i := a (i,i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Symmetric (a : Coeff m) : Prop := ∀ i j, a (i,j) = a (j,i)

def line (p : Fin m → Vec d) := Fintype.linearCombination k p

def squareMap (p : Fin m → Vec d) : Coeff m →ₗ[k] Coeff d :=
  Fintype.linearCombination k
    (fun ij : Fin m × Fin m => fun xy : Fin d × Fin d => p ij.1 xy.1 * p ij.2 xy.2)

theorem diagonal_map (p : Fin m → Vec d) {a : Coeff m} (ha : Symmetric a) :
    diagonal d (squareMap p a) = line p (diagonal m a) := by
  funext i
  let z (j : Fin m × Fin m) := a j * (p j.1 i * p j.2 i)
  have hc : ∑ j : Fin m × Fin m, z j =
      ∑ j : Fin m × Fin m, if j.1 = j.2 then z j else 0 := by
    rw [← sub_eq_zero,← sum_sub_distrib]
    apply sum_ninvolution Prod.swap
    · rintro ⟨u,v⟩
      by_cases he : u = v
      · subst v
        simp
      have hz : z (v,u) = z (u,v) := by
        change a (v,u) * (p v i * p u i) = a (u,v) * (p u i * p v i)
        rw [ha v u,mul_comm (p v i)]
      simp [he,Ne.symm he,hz,CharTwo.add_self_eq_zero]
    · rintro ⟨u,v⟩ hn he
      have h : v = u := congrArg Prod.fst he
      subst v
      simp at hn
    · exact fun _ => mem_univ _
    · exact fun _ => rfl
  have hs (b : k) : b*b = b := by revert b; decide +kernel
  change (squareMap p a) (i,i) = line p (diagonal m a) i
  simp only [squareMap,line,Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul]
  change (∑ j : Fin m × Fin m, z j) = ∑ j, a (j,j) * p j i
  rw [hc,Fintype.sum_prod_type]
  simp [z,hs]

theorem rank_after (p : Fin m → Vec d) (h : d ≤ finrank k (LinearMap.range (line p)))
    (U : Submodule k (Coeff m)) (hu : ∀ a ∈ U, Symmetric a) :
    finrank k (U.map (diagonal m)) + d ≤ finrank k (U.map (squareMap p)) + m := by
  have hle : (U.map (diagonal m)).map (line p) ≤
      (U.map (squareMap p)).map (diagonal d) := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,diagonal_map p (hu x hx)⟩
  have h₁ := (Submodule.finrank_mono hle).trans
    (Submodule.finrank_map_le (diagonal d) (U.map (squareMap p)))
  have h₂ := SixGrowth.rank_map (U.map (diagonal m)) (line p)
  have h₃ := Submodule.finrank_mono (show U.map (diagonal m) ⊓ (line p).ker ≤
      (line p).ker from inf_le_right)
  have h₄ := (line p).finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at h₄
  have aux {w x y z a c : ℕ}
      (hx : x ≤ y) (hw : x + w = z) (hc : w ≤ c)
      (ha : a + c = m) (hb : d ≤ a) : z + d ≤ y + m := by omega
  exact aux h₁ h₂ h₃ h₄ h

end
end UnitDistance.BinaryTower.CoinFive
