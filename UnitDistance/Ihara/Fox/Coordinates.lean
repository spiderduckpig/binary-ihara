module

public import UnitDistance.Ihara.Fox.Descent

@[expose] public section

/-!
# Coordinates on the derivation space

The values on letters give one functional on the product of copies of
`B`. Its restriction to each single coordinate remembers that letter even
when the images of several letters in `B` coincide.
-/

namespace UnitDistance.Ihara.Fox
open UnitDistance.BinaryTower.Presentation Ranks Module
open scoped Classical TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {k B ι : Type} [Field k] [Algebra (ZMod 2) k] [Ring B]
  [Algebra k B] [Algebra (ZMod 2) B] [Fintype ι]
  (R : Set (Free ι))
  (ε : (k ⊗[ZMod 2] AlgebraOf R) →ₐ[k] k)
  (φ : (k ⊗[ZMod 2] AlgebraOf R) →ₐ[k] B)
  (F : ℕ → Submodule k B) (hF : Filtered F)
  (hε : ∀ i, ε ((1 : k) ⊗ₜ[ZMod 2] gen R i) = 0)
  (x : ι → B) (hx : ∀ i, φ ((1 : k) ⊗ₜ[ZMod 2] gen R i) = x i)
  (n : ℕ)

/-- A derivation read on the generators, paired with all the coordinates of a row. -/
def read : Der ε φ F n →ₗ[k] Dual k (ι → B) where
  toFun d := ∑ i, (d.val (embed k R (X i))).comp (LinearMap.proj i)
  map_add' d e := by
    simp only [Submodule.coe_add,LinearMap.add_apply,LinearMap.add_comp,Finset.sum_add_distrib]
  map_smul' c d := by
    simp only [Submodule.coe_smul_of_tower,LinearMap.smul_apply,LinearMap.smul_comp,
      Finset.smul_sum,RingHom.id_apply]

omit [Algebra (ZMod 2) B] in
theorem read_apply (d : Der ε φ F n) (v : ι → B) :
    read R ε φ F n d v = ∑ i, d.val (embed k R (X i)) (v i) := by
  simp only [read,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.proj_apply]

omit [Algebra (ZMod 2) B] in
theorem read_single (d : Der ε φ F n) (i : ι) (b : B) :
    read R ε φ F n d (Pi.single i b) = d.val (embed k R (X i)) b :=
  LinearMap.lsum_piSingle k (fun _ : ι => B) k
    (fun i => d.val (embed k R (X i))) i b

include hε hx in
theorem read_spec (d : Der ε φ F n) (p : Free ι) (b : B) :
    d.val (embed k R p) b = onFree x (read R ε φ F n d) p b := by
  have hp : p ∈ level X 0 := by rw [all_words]; trivial
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w,hw,rfl⟩ := hp
    clear hw
    induction w generalizing b with
    | nil => rw [nil,map_one (embed k R),Der.one,onFree_one]
    | cons i w ih =>
      rw [cons,map_mul (embed k R),Der.mul,onFree_mul R ε φ hε x hx,ih,onFree_X,read_single]
  | zero => simp
  | add a c _ _ ha hc => simp only [map_add,LinearMap.add_apply,ha,hc]
  | smul c a _ ha =>
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl|rfl
    · simp
    · rwa [one_smul]

include hε hx in
theorem read_injective : Function.Injective (read R ε φ F n) := by
  intro d e he
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  induction a using tensor_induction with
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | smul c a ha => rw [map_smul,map_smul,ha]
  | base p =>
    apply LinearMap.ext
    intro b
    rw [read_spec R ε φ F hε x hx,read_spec R ε φ F hε x hx,he]

include hε hx in
theorem read_ker (d : Der ε φ F n) :
    kernelRows R x F n ≤ LinearMap.ker (read R ε φ F n d) := by
  apply sup_le
  · intro v hv
    rw [LinearMap.mem_ker,read_apply]
    exact Finset.sum_eq_zero fun i _ => Der.vanish d _ (mem_W.mp hv i)
  · refine iSup₂_le fun p hp => ?_
    rintro _ ⟨b,rfl⟩
    rw [LinearMap.mem_ker,← onFree_apply,← read_spec R ε φ F hε x hx,
      embed_zero R hp,map_zero,LinearMap.zero_apply]

include hF hε hx in
theorem range_read :
    LinearMap.range (read R ε φ F n) = (kernelRows R x F n).dualAnnihilator := by
  ext u
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · rintro ⟨d,rfl⟩ v hv
    exact read_ker R ε φ F hε x hx n d hv
  · intro hu
    obtain ⟨d,hd⟩ := exists_derivation R ε φ F hF hε x hx n u (fun _ hv => hu _ hv)
    refine ⟨d,LinearMap.pi_ext ?_⟩
    intro i b
    rw [read_single,hd,onFree_X]

end
end UnitDistance.Ihara.Fox
