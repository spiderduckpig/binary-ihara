module

public import UnitDistance.BinaryTower.CyclingTerms

@[expose] public section

/-! Multiplication by the clock adds its exponent to the last component. The first-order formula specializes to every smaller precision. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 850

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
open Slope.Coordinates (extSpace ext_mul base_mem)
variable {M H : Type} [Field M] [Algebra k M] [Group H]
    {d L m n r : ℕ} {C : Cut}

theorem add_clock {a : M} {b : Space M d C m r}
    (he : b - 1 - translate d C m r a ∈ layers M d C m r 2) (z : ℕ) :
    b * (coeR M _ (tick d C m r))^z - 1 -
      (translate d C m r a + (z:M) • singleLetter M d C m r (Fin.last (d+1))) ∈
      layers M d C m r 2 := by
  let t := singleLetter M d C m r (Fin.last (d+1))
  let u := coeR M _ (tick d C m r)
  let v := translate d C m r a
  have ht : t ∈ layers M d C m r 1 := singleLetter_mem _ _ _ _ _
  have hu : u = 1+t := by rw [show u = coeR M _ (1 + letters d C m (2^r) (Fin.last _)) from rfl,map_add,map_one]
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
  simpa only [map_sub,map_one,map_add,map_smul,hp,translate,map_sum,singleLetter,
    expand_single,hφ] using hh

end

end UnitDistance.BinaryTower.Presentation.Cycling
