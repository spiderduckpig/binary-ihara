module

public import UnitDistance.BinaryTower.CyclingSpan
public import UnitDistance.Ihara.High.WildCore

@[expose] public section

/-! The linear term of a local image and its spanning criterion. -/
namespace UnitDistance.Ihara.High.Cycling
open UnitDistance.BinaryTower.Presentation
open UnitDistance.BinaryTower.Presentation.Cycling
  (coeR orb_weight expand expand_single graded_letters single)
open UnitDistance.BinaryTower.Slope.Coordinates (extSpace ext_mul ext_anti base_mem)
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
noncomputable section

variable {M H : Type} [Field M] [Algebra k M] [Group H]
    {d L m n r : ℕ} {C : Cut}

abbrev layers (M : Type) [Field M] [Algebra k M] (d : ℕ) (C : Cut) (m r j : ℕ) :=
  extSpace M (coeR M (D d C m (2^r))).toRingHom (F d C m (2^r) j).toAddSubgroup

theorem singleLetter_eq (M : Type) [Field M] [Algebra k M]
    (d : ℕ) (C : Cut) (m r : ℕ) (i : Fin (d+2)) :
    singleLetter M d C m r i = coeR M _ (letters d C m (2^r) i) := rfl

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

theorem add_clock {a : M} {b : Space M d C m r}
    (he : b - 1 - translate d C m r a ∈ layers M d C m r 2) (z : ℕ) :
    b * (coeR M _ (tick d C m r))^z - 1 -
      (translate d C m r a + (z:M) • singleLetter M d C m r (Fin.last (d+1))) ∈
      layers M d C m r 2 := by
  let t := singleLetter M d C m r (Fin.last (d+1))
  let u := coeR M _ (tick d C m r)
  let v := translate d C m r a
  have ht : t ∈ layers M d C m r 1 := singleLetter_mem _ _ _ _ _
  have hu : u = 1+t := by rw [show u = coeR M _ (1 + letters d C m (2^r) (Fin.last _)) from rfl,map_add,map_one]; rfl
  change b * u^z - 1 - (v + (z:M) • t) ∈ layers M d C m r 2
  induction z with
  | zero => simpa only [pow_zero,mul_one,Nat.cast_zero,zero_smul,add_zero] using he
  | succ z ih =>
    have hm : v + (z:M) • t ∈ layers M d C m r 1 :=
      Submodule.add_mem _ (translate_mem _ _ _ _ _) (Submodule.smul_mem _ _ ht)
    have hb : b * u^z - 1 ∈ layers M d C m r 1 := by
      simpa only [sub_add_cancel] using
        Submodule.add_mem _ (upper (by decide : 1 ≤ 2) ih) hm
    have hh : b * u^(z+1) - 1 - (v + ((z+1:ℕ):M) • t) =
        b * u^z - 1 - (v + (z:M) • t) + (b * u^z - 1)*t := by
      rw [pow_succ,← mul_assoc,hu,mul_add,mul_one,Nat.cast_succ,add_smul,one_smul,
        sub_mul,one_mul]
      abel
    change b * u^(z+1) - 1 - (v + ((z+1:ℕ):M) • t) ∈ _
    rw [hh]
    exact Submodule.add_mem _ ih (multiply (i:=1) (j:=1) hb ht)

theorem expand_mem (φ : D d C L (2^r) →ₐ[k] D d C m (2^r))
    (hφ : ∀ j, φ (letters d C L (2^r) j) = letters d C m (2^r) j)
    {x : Space M d C L r} (hx : x ∈ layers M d C L r n) :
    expand M φ x ∈ layers M d C m r n := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a,ha,rfl⟩ := h
    change expand M φ (coeR M _ a) ∈ _
    rw [expand_single]
    apply base_mem
    change φ a ∈ F d C m (2^r) n
    have h : φ ∘ letters d C L (2^r) = letters d C m (2^r) := funext hφ
    unfold F
    rw [← h,← map_level]
    exact ⟨a,ha,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem LinearTerm.reduce {a : H → M} {z : H → ℕ} {π : H →* Space M d C L r}
    (h : LinearTerm a z π) (φ : D d C L (2^r) →ₐ[k] D d C m (2^r))
    (hφ : ∀ j, φ (letters d C L (2^r) j) = letters d C m (2^r) j)
    {p : H →* Space M d C m r} (hp : ∀ g, expand M φ (π g) = p g) :
    LinearTerm a z p := by
  intro g
  have hh := expand_mem φ hφ (h g)
  simpa only [map_sub,map_one,map_add,map_smul,hp,translate,map_sum,singleLetter_eq,
    expand_single,hφ] using hh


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
    UnitDistance.BinaryTower.Slope.Coordinates.generate (coeR M _).toRingHom S g he hc hg (by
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
    apply UnitDistance.BinaryTower.Slope.Coordinates.recover (fun j : Fin (d+1) => singleLetter M d C m r j.castSucc)
      S U (fun t => UnitDistance.BinaryTower.Slope.Coordinates.Moore.vector (d+1) (c t)) (fun t => π (σ t)-1)
      (UnitDistance.BinaryTower.Slope.Coordinates.Moore.span_full c hb) (fun _ => hh _) _ i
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
end UnitDistance.Ihara.High.Cycling
