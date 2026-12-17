module

public import UnitDistance.BinaryTower.CyclingSpan
public import UnitDistance.BinaryTower.CyclingClockStep

@[expose] public section

/-! Triviality in a positive truncation forces vanishing translation and even clock. The clock detects a nontrivial element in every such quotient. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
variable {M H : Type} [Field M] [Algebra k M] [Group H] {d m r : ℕ} {C : Cut}
    {a : H → M} {z : H → ℕ} {π : H →* Space M d C m r}

theorem extract_letter (M : Type) [Field M] [Algebra k M] (d : ℕ) (C : Cut)
    (hm : 0 < m) (r : ℕ) (i : Fin (d+2)) :
    ∃ p : Space M d C m r →ₗ[M] M, (∀ x ∈ layers M d C m r 2, p x = 0) ∧
      ∀ j, p (singleLetter M d C m r j) = if j = i then 1 else 0 := by
  obtain ⟨l,hl,_,he⟩ := distinct _ (all_quad d C (2^r) hm) i
  let f := (Algebra.linearMap k M).comp l
  refine ⟨extendForm f,?_,?_⟩
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u,hu,rfl⟩ := hx
      change extendForm f ((1:M) ⊗ₜ[k] u) = 0
      have h := LinearMap.mem_ker.mp (hl hu)
      rw [extendForm_tmul,one_mul]
      change algebraMap k M (l u) = _
      rw [h,map_zero]
    | zero => rw [map_zero]
    | add _ _ _ _ ha hb => rw [map_add,ha,hb,zero_add]
    | smul _ _ _ h => rw [map_smul,h,smul_zero]
  intro j
  change extendForm f ((1:M) ⊗ₜ[k] (gen _ j)) = _
  rw [extendForm_tmul,one_mul]
  change algebraMap k M (l _) = _
  rw [he]
  split <;> simp

theorem LinearTerm.detect [CharP M 2] (h : LinearTerm a z π) (hm : 0 < m)
    {g : H} (hg : π g = 1) : Even (z g) ∧ a g = 0 := by
  have he (j : Fin (d+2)) :
      (∑ i : Fin (d+1), a g ^ (2^i.val) * (if i.castSucc = j then (1:M) else 0)) +
        (z g : M) * (if Fin.last (d+1) = j then 1 else 0) = 0 := by
    obtain ⟨p,hp,hb⟩ := extract_letter M d C hm r j
    have hs := hp _ (h g)
    rw [hg,sub_self,zero_sub,map_neg,neg_eq_zero,map_add,translate,map_sum] at hs
    simpa only [map_smul,smul_eq_mul,hb] using hs
  constructor
  · have hv : (z g:M) = 0 := by
      simpa only [Fin.castSucc_ne_last,↓reduceIte,mul_zero,sum_const_zero,zero_add,
        mul_one] using he (Fin.last (d+1))
    exact even_iff_two_dvd.mpr ((CharP.cast_eq_zero_iff M 2 _).mp hv)
  have hv := he ((0:Fin (d+1)).castSucc)
  simpa only [Fin.castSucc_inj,Ne.symm (Fin.castSucc_ne_last (0:Fin (d+1))),↓reduceIte,mul_zero,add_zero,
    mul_ite,mul_one,sum_ite_eq',mem_univ,Fin.val_zero,pow_zero,pow_one] using hv

theorem LinearTerm.card [CharP M 2] [Finite H] (h : LinearTerm a z π) (hm : 0 < m)
    (ht : ∃ g, z g = 1) : 2 ≤ Nat.card (H ⧸ π.ker) := by
  obtain ⟨g,hg⟩ := ht
  have hn : QuotientGroup.mk g ≠ (1 : H ⧸ π.ker) := by
    intro he
    have hh := (h.detect hm (g:=g) ((QuotientGroup.eq_one_iff _).mp he)).1
    rw [hg] at hh
    exact Nat.not_even_one hh
  let : Nontrivial (H ⧸ π.ker) := ⟨_,_,hn⟩
  let := Fintype.ofFinite (H ⧸ π.ker)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

end

end UnitDistance.BinaryTower.Presentation.Cycling
