module

public import UnitDistance.Ihara.ResidueImage

@[expose] public section

/-!
# The smooth local basis

Use a pair of coefficients at each quadratic step. Equality of the
total number of residue coordinates forces uniqueness in this basis.
-/
namespace UnitDistance.Ihara.Residue
open Seed Code
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev Double (M : Type) := M × M
abbrev Block (M : Type) := Double (Double (Double (Double (Double M))))

section Evaluation
variable {A M : Type} [CommRing A]

def step (f : M → A) (y : A) (q : Double M) := f q.1 + f q.2*y

def five (f : M → A) (y e a b c : A) : Block M → A :=
  step (step (step (step (step f y) e) a) b) c

theorem card_block (M : Type) :
    Nat.card (Block M) = Nat.card M ^ 32 := by
  simp only [Block,Double,Nat.card_prod]
  ring

variable {R : Type} [Field R] [Algebra R A]

theorem range_step (S : Subalgebra R A) {f : M → A}
    (hf : Set.range f = S) (y : A) (hy : y^2+y ∈ S) :
    Set.range (step f y) = extend S y hy := by
  ext z
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨⟨f a,show f a ∈ (S : Set A) by rw [← hf]; exact Set.mem_range_self _⟩,
      ⟨f b,show f b ∈ (S : Set A) by rw [← hf]; exact Set.mem_range_self _⟩,rfl⟩
  · rintro ⟨a,b,rfl⟩
    obtain ⟨x,hx⟩ := (show a.val ∈ Set.range f by rw [hf]; exact a.property)
    obtain ⟨t,ht⟩ := (show b.val ∈ Set.range f by rw [hf]; exact b.property)
    exact ⟨(x,t),by simp [step,hx,ht]⟩

theorem range_five (S : Subalgebra R A) {f : M → A}
    (hf : Set.range f = S) (y e a b c : A)
    (hy : y^2+y ∈ S) (he : e^2+e ∈ extend S y hy)
    (ha : a^2+a ∈ S) (hb : b^2+b ∈ S) (hc : c^2+c ∈ S) :
    ∃ T : Subalgebra R A, Set.range (five f y e a b c) = T ∧
      S ≤ T ∧ y ∈ T ∧ e ∈ T ∧ a ∈ T ∧ b ∈ T ∧ c ∈ T := by
  let S1 := extend S y hy
  let S2 := extend S1 e he
  have h01 : S ≤ S1 := base_le _ _ _
  have h12 : S1 ≤ S2 := base_le _ _ _
  have h02 := h01.trans h12
  let S3 := extend S2 a (h02 ha)
  have h23 : S2 ≤ S3 := base_le _ _ _
  have h03 := h02.trans h23
  let S4 := extend S3 b (h03 hb)
  have h34 : S3 ≤ S4 := base_le _ _ _
  have h04 := h03.trans h34
  let S5 := extend S4 c (h04 hc)
  have h45 : S4 ≤ S5 := base_le _ _ _
  have h35 := h34.trans h45
  have h25 := h23.trans h35
  have h15 := h12.trans h25
  have g1 := range_step S hf y hy
  have g2 := range_step S1 g1 e he
  have g3 := range_step S2 g2 a (h02 ha)
  have g4 := range_step S3 g3 b (h03 hb)
  exact ⟨S5,range_step S4 g4 c (h04 hc),h04.trans h45,
    h15 (gen_mem _ _ _),h25 (gen_mem _ _ _),h35 (gen_mem _ _ _),
    h45 (gen_mem _ _ _),gen_mem _ _ _⟩

end Evaluation

variable {I K M : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]

def first (r : I → Row K) (i : I) := (r i).w / D (r i).x

def eval (f : M → I → K) (r : I → Row K) : Block M → I → K :=
  five f (first r) (fun i => (r i).ze) (fun i => (r i).z0)
    (fun i => (r i).z1) (fun i => (r i).z2)

theorem first_eq {r : Row K} (hr : r.Valid) :
    (r.w/D r.x)^2 + r.w/D r.x = B r.x * (D r.x)⁻¹ := by
  have hd := hr.1
  field_simp
  linear_combination hr.2.1 + D r.x * twice r.w

theorem full_range [Finite I] [Finite K] {d : ℕ} (hc : Nat.card K = 2^d)
    {r : I → Row K} (hr : Fiber r d)
    (S : Subalgebra (ZMod 2) (I → K)) {f : M → I → K} (hf : Set.range f = S)
    (hx : (fun i => (r i).x) ∈ S) (hu : (fun i => (D (r i).x)⁻¹) ∈ S) :
    Function.Surjective (eval f r) := by
  let x := fun i => (r i).x
  let w := fun i => (r i).w
  let v := fun i => (D (r i).x)⁻¹
  have hB : B x ∈ S := S.add_mem (S.pow_mem hx 2) hx
  have hD : D x ∈ S := S.add_mem (S.add_mem (S.pow_mem hx 3) hx) S.one_mem
  have hy : first r ^ 2 + first r ∈ S := by
    rw [show first r ^ 2 + first r = B x * v from funext (fun i => first_eq (hr.valid i))]
    exact S.mul_mem hB hu
  have hw : D x * first r = w := by
    ext i
    exact mul_div_cancel₀ _ (hr.valid i).1
  have as_mem (T : Subalgebra (ZMod 2) (I → K)) (hST : S ≤ T) (z u : I → K)
      (hu' : u ∈ T) (hz : ∀ i, AS (x i) (z i) (u i)) : z^2+z ∈ T := by
    have he : z^2+z = v^3*(B x*u) := by
      ext i
      change z i ^ 2 + z i = (D (x i))⁻¹^3*(B (x i)*u i)
      rw [← hz i,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero 3 (hr.valid i).1)]
    rw [he]
    exact T.mul_mem (T.pow_mem (hST hu) 3) (T.mul_mem (hST hB) hu')
  let T := extend S (first r) hy
  have ht : S ≤ T := base_le _ _ _
  have hw' : w ∈ T := hw ▸ T.mul_mem (ht hD) (gen_mem _ _ _)
  obtain ⟨U,hU,hSU,hY,hE,hA,hF,hG⟩ := range_five S hf (first r)
    (fun i => (r i).ze) (fun i => (r i).z0) (fun i => (r i).z1) (fun i => (r i).z2) hy
    (as_mem T ht _ (B x+w) (T.add_mem (ht hB) hw') (fun i => (hr.valid i).2.2.1))
    (as_mem S le_rfl _ 1 S.one_mem (fun i => (hr.valid i).2.2.2.1))
    (as_mem S le_rfl _ x hx (fun i => (hr.valid i).2.2.2.2.1))
    (as_mem S le_rfl _ (x^2) (S.pow_mem hx 2) (fun i => (hr.valid i).2.2.2.2.2))
  have hwU : w ∈ U := hw ▸ U.mul_mem (hSU hD) hY
  have htop := full_fiber hc hr U (hSU hx) hwU hE hA hF hG
  intro z
  change z ∈ Set.range (five f (first r) (fun i => (r i).ze) (fun i => (r i).z0)
    (fun i => (r i).z1) (fun i => (r i).z2))
  rw [hU,htop]
  trivial

theorem basis [Finite I] [Finite K] [Finite M] {d t : ℕ} (hc : Nat.card K = 2^d)
    {r : I → Row K} (hr : Fiber r d)
    (S : Subalgebra (ZMod 2) (I → K)) {f : M → I → K} (hf : Set.range f = S)
    (hx : (fun i => (r i).x) ∈ S) (hu : (fun i => (D (r i).x)⁻¹) ∈ S)
    (hm : Nat.card M ≤ 2^t) (hd : t*32 = d*Nat.card I) :
    Function.Bijective (eval f r) := by
  apply (full_range hc hr S hf hx hu).bijective_of_nat_card_le
  rw [card_block,Nat.card_fun,hc,← pow_mul,← hd,pow_mul]
  exact Nat.pow_le_pow_left hm _

end
end UnitDistance.Ihara.Residue
