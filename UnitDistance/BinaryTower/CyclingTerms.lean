module

public import UnitDistance.BinaryTower.CyclingSeed

@[expose] public section

/-! The scalar-extended filtration and the translation and clock terms of a finite image. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
open Slope.Coordinates (extSpace ext_mul ext_anti base_mem)
variable {M H : Type} [Field M] [Algebra k M] [Group H]
    {d L m n r : ℕ} {C : Cut}

abbrev layers (M : Type) [Field M] [Algebra k M] (d : ℕ) (C : Cut) (m r j : ℕ) :=
  extSpace M (coeR M (D d C m (2^r))).toRingHom (F d C m (2^r) j).toAddSubgroup

abbrev singleLetter (M : Type) [Field M] [Algebra k M] (d : ℕ) (C : Cut) (m r : ℕ)
    (i : Fin (d+2)) := coeR M _ (letters d C m (2^r) i)

def translate (d : ℕ) (C : Cut) (m r : ℕ) (a : M) : Space M d C m r :=
  ∑ i : Fin (d+1), a^(2^i.val) • singleLetter M d C m r i.castSucc

def LinearTerm (a : H → M) (z : H → ℕ) (π : H →* Space M d C m r) : Prop :=
  ∀ g, π g - 1 - (translate d C m r (a g) +
    (z g:M) • singleLetter M d C m r (Fin.last (d+1))) ∈ layers M d C m r 2

theorem singleLetter_mem (d : ℕ) (C : Cut) (m r : ℕ) (i : Fin (d+2)) :
    singleLetter M d C m r i ∈ layers M d C m r 1 :=
  base_mem _ M (letter _ _)

theorem translate_mem (d : ℕ) (C : Cut) (m r : ℕ) (a : M) :
    translate d C m r a ∈ layers M d C m r 1 :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (singleLetter_mem _ _ _ _ _)

theorem upper {i j : ℕ} (h : i ≤ j) :
    layers M d C m r j ≤ layers M d C m r i :=
  ext_anti _ (down (letters d C m (2^r)) h)

theorem multiply {i j : ℕ} {x y : Space M d C m r}
    (hx : x ∈ layers M d C m r i) (hy : y ∈ layers M d C m r j) :
    x*y ∈ layers M d C m r (i+j) :=
  ext_mul _ (orb_weight (letters d C m (2^r)) (2^r)) hx hy

theorem layer_bot (M : Type) [Field M] [Algebra k M] (d : ℕ) (C : Cut) (m r : ℕ) :
    layers M d C m r (m+1) = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  change a ∈ F d C m (2^r) (m+1) at ha
  rw [terminal,Submodule.mem_bot] at ha
  rw [ha,map_zero]; exact Submodule.zero_mem _

theorem LinearTerm.mem {a : H → M} {z : H → ℕ} {π : H →* Space M d C m r}
    (h : LinearTerm a z π) (g : H) : π g - 1 ∈ layers M d C m r 1 := by
  have hu := upper (by decide : 1 ≤ 2) (h g)
  have hx := Submodule.add_mem _ (translate_mem d C m r (a g))
    (Submodule.smul_mem _ (z g:M) (singleLetter_mem d C m r (Fin.last (d+1))))
  simpa only [sub_add_cancel] using Submodule.add_mem _ hu hx

theorem LinearTerm.vanish {a : H → M} {z : H → ℕ} {π : H →* Space M d C m r}
    (h : LinearTerm a z π) (l : List H) (hl : l.length = m+1) :
    (l.map (fun g => π g - 1)).prod = 0 := by
  have he (s : List H) : (s.map (fun g => π g - 1)).prod ∈ layers M d C m r s.length := by
    induction s with
    | nil =>
      rw [List.map_nil,List.prod_nil,← map_one (coeR M (D d C m (2^r)))]
      exact base_mem _ M (unit _)
    | cons g s ih =>
      rw [List.map_cons,List.prod_cons,List.length_cons,Nat.add_comm s.length 1]
      exact multiply (h.mem _) ih
  have hv := he l
  rwa [hl,layer_bot,Submodule.mem_bot] at hv

end

end UnitDistance.BinaryTower.Presentation.Cycling
