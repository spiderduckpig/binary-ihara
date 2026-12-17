module

public import UnitDistance.Ihara.SeedBasis
public import UnitDistance.Ihara.ChartValues

@[expose] public section

/-!
# Integral coefficients in a quadratic presentation

Work inside a single ambient field. The graph of the conjugation on
pairs is a subalgebra. Applying a monic polynomial in that graph shows
that the conjugate is integral, even if the conjugation does not extend
to an automorphism of the ambient field.
-/
namespace UnitDistance.Ihara.Chart
open Seed Code Polynomial Curve
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {K M : Type} [Field K] [Algebra k K] [CharP K 2] {s : Set K}

theorem graph_integral (G : Subalgebra k (K × K))
    (hg : ∀ x ∈ s, (x,x) ∈ G)
    (hu : ∀ w : K, (0,w) ∈ G → w = 0)
    {x y : K} (h : (x,y) ∈ G) (hx : x ∈ normalization s) : y ∈ normalization s := by
  let R := Algebra.adjoin k s
  have diag (a : K) (ha : a ∈ R) : (a,a) ∈ G := by
    induction ha using Algebra.adjoin_induction with
    | mem a he => exact hg a he
    | algebraMap c => exact G.algebraMap_mem c
    | add a b _ _ ha hb => exact G.add_mem ha hb
    | mul a b _ _ ha hb => exact G.mul_mem ha hb
  have hp (p : Polynomial R) : (aeval x p,aeval y p) ∈ G := by
    induction p using Polynomial.induction_on with
    | C c =>
      rw [aeval_C,aeval_C]
      exact diag _ c.property
    | add p q hp hq =>
      rw [map_add (aeval x),map_add (aeval y)]
      exact G.add_mem hp hq
    | monomial n c ih =>
      rw [pow_succ,← mul_assoc,map_mul (aeval x),map_mul (aeval y),aeval_X,aeval_X]
      exact G.mul_mem ih h
  change IsIntegral R x at hx
  change IsIntegral R y
  obtain ⟨p,hm,hz⟩ := hx
  refine ⟨p,hm,hu _ ?_⟩
  rw [← hz]
  exact hp p

theorem step_inj {f : M → K} {y : K} (hi : Function.Injective (Residue.step f y)) :
    Function.Injective f := by
  intro a b h
  have he : Residue.step f y (a,a) = Residue.step f y (b,a) := by simp [Residue.step,h]
  exact congrArg Prod.fst (hi he)

theorem as_integral {y : K} (h : y^2+y ∈ normalization s) : y ∈ normalization s := by
  change IsIntegral (Algebra.adjoin k s) y
  apply trace_norm (y:=y+1)
  · rw [← add_assoc,twice,zero_add]
    exact isIntegral_one
  · rw [mul_add,mul_one,← pow_two]
    exact h

theorem step_integral {f : M → K} {y : K} (S : Subalgebra k K)
    (hf : Set.range f = S) (hs : ∀ x ∈ s, x ∈ S)
    (hy : y^2+y ∈ S) (hi : Function.Injective (Residue.step f y))
    (hint : y ∈ normalization s) (z : Residue.Double M) :
    Residue.step f y z ∈ normalization s ↔
      f z.1 ∈ normalization s ∧ f z.2 ∈ normalization s := by
  let D := S.val.prod S.val
  let Y := (y,y+1)
  have hY : Y^2 + Y ∈ D.range := by
    refine ⟨⟨_,hy⟩,Prod.ext rfl ?_⟩
    change y^2 + y = (y+1)^2 + (y+1)
    rw [add_pow_char (p:=2),one_pow]
    linear_combination -(twice (1:K))
  let G := Residue.extend D.range Y hY
  have hd (a : K) (ha : a ∈ S) : (a,a) ∈ G :=
    (Residue.base_le D.range Y hY) ⟨⟨a,ha⟩,rfl⟩
  have hz (w : K) (hw : (0,w) ∈ G) : w = 0 := by
    obtain ⟨a,b,he⟩ := hw
    obtain ⟨aa,haa⟩ := a.property
    obtain ⟨bb,hbb⟩ := b.property
    rw [← haa,← hbb] at he
    obtain ⟨u,hu⟩ := show aa.val ∈ Set.range f by rw [hf]; exact aa.property
    obtain ⟨v,hv⟩ := show bb.val ∈ Set.range f by rw [hf]; exact bb.property
    obtain ⟨c,hc⟩ := show (0:K) ∈ Set.range f by rw [hf]; exact S.zero_mem
    have h0 : aa.val + bb.val*y = 0 := congrArg Prod.fst he
    have h1 : aa.val + bb.val*(y+1) = w := congrArg Prod.snd he
    have hp : Residue.step f y (u,v) = Residue.step f y (c,c) := by
      simp [Residue.step,hu,hv,hc,h0]
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hi hp)
    simp [← hu,← hv,hc] at h1
    exact h1.symm
  have hm (x : M) : f x ∈ S := by
    change f x ∈ (S : Set K)
    rw [← hf]
    exact Set.mem_range_self _
  constructor
  · intro ht
    have hconj : f z.1 + f z.2*(y+1) ∈ normalization s :=
      graph_integral G (fun x h => hd x (hs x h)) hz
        (G.add_mem (hd _ (hm z.1)) (G.mul_mem (hd _ (hm z.2)) (Residue.gen_mem _ _ _))) ht
    have hb : f z.2 ∈ normalization s := by
      have hh := (normalization s).sub_mem hconj ht
      rwa [show f z.1 + f z.2*(y+1) - Residue.step f y z = f z.2 by
        unfold Residue.step; ring] at hh
    exact ⟨by simpa [Residue.step] using
      (normalization s).sub_mem ht ((normalization s).mul_mem hb hint),hb⟩
  · exact fun h => (normalization s).add_mem h.1 ((normalization s).mul_mem h.2 hint)

end
end UnitDistance.Ihara.Chart
