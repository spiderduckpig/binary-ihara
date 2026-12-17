module

public import UnitDistance.BinaryTower.CyclingTerms
public import UnitDistance.BinaryTower.GroupSpan

@[expose] public section

/-! Inertia spans all the inertia coordinates by the Moore determinant argument. One clock step supplies the last generator. Lift from degree one by the word filtration. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
variable {M H : Type} [Field M] [Algebra k M] [Group H] {d m r : ℕ} {C : Cut}

theorem graded_letters {R : Type} [Ring R] [Algebra k R] (x : Fin (d+2) → R) :
    ∃ w : ℕ → R, Weights (fun n => (level x n).toAddSubgroup) w ∧
      Slope.Coordinates.Graded (fun n => (level x n).toAddSubgroup) w (d+2) ∧
      ∀ i : Fin (d+2), w i.val = x i := by
  let w : ℕ → R := fun i => x ⟨i%(d+2),Nat.mod_lt i (by omega)⟩
  have hw (i : Fin (d+2)) : w i.val = x i := congrArg x (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  refine ⟨w,⟨unit x,fun _ _ h => down x h,fun ha hb => mul ha hb,fun _ => letter _ _⟩,?_,hw⟩
  intro n
  apply (graded x n).trans
  apply sup_le_sup _ le_rfl
  apply AddSubgroup.closure_mono
  rintro _ ⟨l,hl,rfl⟩
  exact ⟨l,hl,by rw [Slope.Coordinates.word,show (fun i : Fin (d+2) => w i.val) = x from funext hw]; rfl⟩

theorem lift_first (π : H →* Space M d C m r)
    (h : ∀ i, singleLetter M d C m r i ∈
      (closure (E:=M) π).toSubmodule ⊔ layers M d C m r 2) :
    Submodule.span M (Set.range π) = ⊤ := by
  let x := letters d C m (2^r)
  let S := closure (E:=M) π
  have ht : level x (m+1) = ⊥ := terminal _ _ _ _
  have he : (level x 0).toAddSubgroup = ⊤ := by rw [whole]; rfl
  have hc : (level x (m+1)).toAddSubgroup = ⊥ := by rw [ht]; rfl
  obtain ⟨w,g,hg,hw⟩ := graded_letters x
  have hf : ∀ a, coeR M _ a ∈ S :=
    Slope.Coordinates.generate (coeR M _).toRingHom S g he hc hg (by
      intro i
      rw [hw]
      exact h i)
  apply top_unique
  intro t ht'
  clear ht'
  apply in_span M π
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | tmul z a =>
    rw [single]
    exact Submodule.smul_mem S.toSubmodule z (hf a)

theorem LinearTerm.span {a : H → M} {z : H → ℕ} {π : H →* Space M d C m r}
    (h : LinearTerm a z π) (ht : ∃ g, z g = 1)
    {B : Type} [Field B] [Fintype B] (c : B →+* M) (hb : Fintype.card B = 2^(d+1))
    (hv : ∀ t : B, ∃ g, z g = 0 ∧ a g = c t) :
    Submodule.span M (Set.range π) = ⊤ := by
  let S := (closure (E:=M) π).toSubmodule
  let U := layers M d C m r 2
  let V := S ⊔ U
  have hh (g : H) : π g - 1 ∈ S :=
    (closure (E:=M) π).sub_mem (base M π g) (closure (E:=M) π).one_mem
  choose σ hσ using hv
  have hfirst (i : Fin (d+1)) : singleLetter M d C m r i.castSucc ∈ V := by
    apply Slope.Coordinates.recover (fun j : Fin (d+1) => singleLetter M d C m r j.castSucc)
      S U (fun t => Slope.Coordinates.Moore.vector (d+1) (c t)) (fun t => π (σ t)-1)
      (Slope.Coordinates.Moore.span_full c hb) (fun _ => hh _) _ i
    intro t
    have hh' := h (σ t)
    rw [(hσ t).1,(hσ t).2,Nat.cast_zero,zero_smul,add_zero] at hh'
    exact hh'
  apply lift_first π
  refine Fin.lastCases ?_ hfirst
  obtain ⟨g,hg⟩ := ht
  have he := h g
  rw [hg,Nat.cast_one,one_smul] at he
  have hu : translate d C m r (a g) ∈ V :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hfirst i))
  have hd := V.sub_mem (show π g-1 ∈ V from Submodule.mem_sup_left (hh g))
    (Submodule.mem_sup_right he)
  rw [sub_sub_cancel] at hd
  simpa only [add_sub_cancel_left] using V.sub_mem hd hu

end

end UnitDistance.BinaryTower.Presentation.Cycling
