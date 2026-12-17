module

public import UnitDistance.BinaryTower.CoinFiveDiagonal

@[expose] public section

/-! Pass the given generators to first-layer coordinates. Their products modulo
the third power transform by the same change of coordinates in both factors. -/
namespace UnitDistance.BinaryTower.CoinFive
open GroupAugmentation Module
open TenGrowth (k layer Coeff letter evaluate)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

variable {m d : ℕ} {Q : Type} [Group Q]

abbrev Ambient (Q : Type) [Group Q] := A k Q

def mult (b : Fin d → Ambient Q) : Coeff d →ₗ[k] Ambient Q :=
  Fintype.linearCombination k (fun ij : Fin d × Fin d => b ij.1 * b ij.2)

theorem tensor_eval (b : Fin d → Ambient Q) (u v : Vec d) :
    mult b (fun xy => u xy.1 * v xy.2) =
      Fintype.linearCombination k b u * Fintype.linearCombination k b v := by
  simp only [mult,Fintype.linearCombination_apply,Fintype.sum_prod_type,Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [smul_mul_assoc,mul_smul_comm,mul_smul]

theorem mult_proj (p : Fin m → Vec d) (b : Fin d → Ambient Q) (a : Coeff m) :
    mult b (squareMap p a) = mult (Fintype.linearCombination k b ∘ p) a := by
  unfold squareMap
  rw [Fintype.linearCombination_apply,map_sum]
  change (∑ i : Fin m × Fin m, mult b (a i • (fun xy => p i.1 xy.1 * p i.2 xy.2))) =
    ∑ i : Fin m × Fin m, a i • (Fintype.linearCombination k b (p i.1) *
      Fintype.linearCombination k b (p i.2))
  exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,tensor_eval])

theorem prod_error {x y u v : Ambient Q} (hx : x ∈ power k Q 1)
    (hy : y ∈ power k Q 1) (hu : x-u ∈ power k Q 2) (hv : y-v ∈ power k Q 2) :
    x*y - u*v ∈ power k Q 3 := by
  have hu' : u ∈ power k Q 1 := by
    simpa using (power k Q 1).sub_mem hx (power_succ_le k Q 1 hu)
  have hh := (power k Q 3).add_mem (mul_mem_add k Q hu hy) (mul_mem_add k Q hu' hv)
  rw [sub_mul,mul_sub,sub_add_sub_cancel] at hh
  exact hh

theorem mult_error (p : Fin m → Vec d) (b : Fin d → Ambient Q)
    (v : Fin m → Q)
    (h : ∀ i, letter v i - Fintype.linearCombination k b (p i) ∈ power k Q 2)
    (a : Coeff m) :
    evaluate v a - mult b (squareMap p a) ∈ power k Q 3 := by
  rw [mult_proj]
  change (∑ ij : Fin m × Fin m, a ij • (letter v ij.1 * letter v ij.2)) -
    (∑ ij : Fin m × Fin m, a ij •
      (Fintype.linearCombination k b (p ij.1) * Fintype.linearCombination k b (p ij.2))) ∈ _
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun ij _ => ?_
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ (prod_error (by simp [letter,power_one])
    (by simp [letter,power_one]) (h ij.1) (h ij.2))

theorem coords [Fintype Q] (v : Fin m → Q) (hv : Subgroup.closure (Set.range v) = ⊤) :
    ∃ d, ∃ (b : Fin d → Ambient Q) (p : Fin m → Vec d),
      layer Q 1 = d ∧ d ≤ finrank k (LinearMap.range (line p)) ∧
      ∀ a, evaluate v a - mult b (squareMap p a) ∈ power k Q 3 := by
  obtain ⟨d,b,hd,_,hb⟩ := TenGrowth.representatives _ _ (power_succ_le k Q 1)
  let B := Fintype.linearCombination k b
  have hp (i : Fin m) : ∃ x, letter v i - B x ∈ power k Q 2 := by
    have hi := hb (show letter v i ∈ power k Q 1 by simp [power_one,letter])
    rw [← Fintype.range_linearCombination] at hi
    obtain ⟨_,⟨x,rfl⟩,y,hy,he⟩ := Submodule.mem_sup.mp hi
    exact ⟨x,by rw [← he,show B x = Fintype.linearCombination k b x from rfl,
      add_sub_cancel_left]; exact hy⟩
  choose p hp using hp
  refine ⟨d,b,p,by unfold layer; omega,?_,mult_error p b v hp⟩
  let U := LinearMap.range (line p)
  have hi : power k Q 1 ≤ U.map B ⊔ power k Q 2 := by
    apply (TenGrowth.first_span v hv).trans
    refine sup_le ?_ le_sup_right
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hmem : p i ∈ U := by
      refine ⟨Pi.single i 1,?_⟩
      simp [line]
    exact Submodule.mem_sup.mpr ⟨_,⟨_,hmem,rfl⟩,_,hp i,by simp⟩
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (U.map B) (power k Q 2)
  have hm := Submodule.finrank_mono hi
  have hl := Submodule.finrank_map_le B U
  have aux {a b c e f g : ℕ}
      (hd : d+a=b) (hr : c+e=f+a) (hm : b≤c) (hl : f≤g) : d≤g := by omega
  exact aux hd hr hm hl

end
end UnitDistance.BinaryTower.CoinFive
